"""
Name:        memory.py
Description: the game's variables, tables and hardware registers by name: work RAM variables as C
             lvalues laid over the original RAM, program ROM tables as arrays, the board's registers as
             named addresses
Version:     0.2.0
Created:     12-10-2026
Modified:    10-12-2026
Author:      Sebastian Toyos

Work RAM (0x200000-0x20FFFF) keeps the layout the board gives it, so the state compares byte for byte with
the reference. A variable is a macro for a typed lvalue at its address (game/support.h: RAM8, RAM16, RAM32):
"frames_to_wait = 1;", "unk_20E5A2 &= 0x7Fu;". One the code reads with an index ("[R0]") is an array:
"unk_20E590[r0]". With STATE (the game's profile), the work RAM is the game's state instead, one structure
the C reaches through a pointer: each variable a field of it at its place ("game->frames_to_wait = 1;"),
the blocks STATE_BLOCKS names between them (state_declaration); a place the code works out by its address
is still the byte there ("RAM8(settings_magic_ADDRESS + offset)"). The program ROM's data is read the same
way through rom(): "rom_10B6CC[r1]". The board's registers keep going through the bus (reading or writing
them does things), by name: "mem_write8(IO_PORT_D, r2)".

Names come from symbols.txt (var, io and table lines, disassemble.load_names). Whatever has none yet
gets one made of its address, with the width the code uses most: unk_ for work RAM, rom_ for tables,
and the board area for registers (VIDEO_, IO_...). An access with another width than the variable's,
or into the middle of it, says so (AS16(name), AT8(name, 1)). An index the analysis cannot show to be
small stays an address ("RAM16(0x20E562u + r3)"), so it wraps the way the V60's did.

Writes that do something besides storing (the protection device at 0x20E5C4, see machine.c) keep going
through the bus.

The program ROM shows up several times in the address space (game_profile.rom.PROGRAM_AREAS): code that runs in
a mirror reads its tables through that mirror. A table is named, and read, at its own copy.

The map above is the V60's. Another program sets its own in the module's names below (MAP and the rest;
tools/decompile_sound.py: the Z80's shared RAM, ROM, sample bank and RF5C68).
"""
import re
from collections import Counter

from v60 import ir

from . import cprint
from . import pointers
from . import nested_records

WORK_RAM = (0, 0)
ROM_AREAS = ((0x000000, 0x200000), (0xF00000, 0x1000000))    # the program ROM, the first area holding it whole
ADDRESS_MASK = 0xFFFFFF
ADDRESS_DIGITS = 6
RAM_MACRO, ROM_MACRO = "RAM", "ROM"          # the lvalue and rvalue macros (game/support.h) ...
RAM_FUNCTION, ROM_FUNCTION = "ram", "rom"    # ... and what gives a pointer into either
BOARD_MACRO, BOARD_FUNCTION = "BOARD", "board"    # ... and into the board's plain memories (PLAIN_HARDWARE)
BOARD_BYTE_FUNCTION = "board"                     # ... a byte of those (a game whose board keeps 16-bit words in the host's order: its lane)
# the areas of HARDWARE the code uses as plain memory (the video RAM, the sprite RAM, the RAM the sound
# program shares): what symbols.txt names there is a variable of the board, an lvalue through board();
# a name anywhere else is a register of a device, which the bus hands every read and write (io_read8...)
PLAIN_HARDWARE = ()
PAGED = True                                 # tables read with 16-bit arithmetic inside their 64 KB page
PLAYER_FIELDS = ()                           # reached by the player's number (pointers.py), not as tables
CANONICAL = lambda address: address      # the copy of the ROM tables are named by
NAMED_COPIES = True    # a constant in another copy of the ROM is named by its own copy's place (game_profile.py:
                       # False where such a constant may be no address)
ROM_NAMES_FROM = 0x1000                      # constants below are numbers, never ROM addresses (the vectors)
# the program's tables as data the game loads from its assets: each one a pointer of its own (NAME_data)
# that the runtime sets from the game's table registry (table.c: game_tables), read by name (NAME[i]),
# never through ROM_FUNCTION and the table's address
LOADED_TABLES = False
# a read of the program ROM at a table's or data label's address plus an offset worked out ("NAME_ADDRESS + x") that no
# NAME[i] takes is TABLE{bits}(NAME, offset) (emit.py's table_offset): by the program's address, so past the table it
# is what the cartridge has there, as the original reads. TABLE reads by data_at, which stops where the bus gives a byte
# (the work RAM, a register, nothing there): a read that is by data_at already (DATA16(...)) is a TABLE whatever its
# offset; one over the bus only where its address cannot leave one of these areas, [(start, end)], where the two give
# the same byte (offset_range). Empty: off. With LOADED_TABLES; the generator defines the NAME_ADDRESS of the labels in
# emitter.table_labels
TABLE_OFFSETS = ()
# write a variable's, table's or data label's #define NAME_ADDRESS 0x... in ram.h even when no C text reads it
# (False: only those the C reads by address)
UNREAD_ADDRESSES = True
NOTES = {
    "variables": ["/* the game's variables in work RAM; SCREEN_1 and SCREEN_2 are the blocks of the two screens,",
                  "   which the code reaches through screen (R25 of the task that runs each) */"],
    "scoped": ["/* work RAM as one family of functions uses it (their scratch variables) */"],
    "tables": ["/* data in the program ROM the code reads */"],
    "hardware": ["/* the board's registers (read and written through the bus) */"],
}
TYPES = {8: "uint8_t", 16: "uint16_t", 32: "uint32_t"}
SIGNED = {"u8": (8, False), "s8": (8, True), "u16": (16, False), "s16": (16, True),
          "u32": (32, False), "s32": (32, True)}
BUS_ONLY = []    # writes a device on the bus watches in work RAM (SegaSonic: its protection)
VARIABLES = None    # where the game's variables start, as a constant base (R24: GAME_VARIABLES)
# work RAM addresses with a name of their own: the blocks of the two screens (R25 of each task) and the race
# records (each screen's, and the copy of them each screen keeps)
NAMED_BASES = {}
# The game's state as one structure the C reaches through a pointer of this name (game->frame_count): the
# work RAM, its variables at their places and its blocks (STATE_BLOCKS) between them, laid out as the board
# has it so that each frame's state compares byte for byte with the original's. None: each variable a macro
# over its address (RAM16(NAME_ADDRESS))
STATE = None
# (address, member, structure or None, count of structures or bytes) of the blocks of STATE's structure
STATE_BLOCKS = ()
# what STATE's structure is, as its static asserts say it (the sound program's: the RAM it shares)
STATE_MEMORY = "the work RAM"
# The board's plain memories (PLAIN_HARDWARE) as areas of the game's native video and sound layer, each one
# structure the C reaches through a pointer, as STATE is the work RAM: {area of HARDWARE: (pointer, structure,
# the C of the board's bytes it lays over)}, e.g. {"VIDEO": ("video", "video_ram", "s32_board.video_ram")}. Its
# variables (symbols.txt io lines there) are its members at their places (video->video_control), and its bytes
# are the board's memory itself, which the board's devices read as the program runs (projection.c points it
# there). Empty: each variable a macro over its address (BOARD16(NAME_ADDRESS))
BOARD_AREAS = {}
# the game's own rewrite of the C before it is written, a module with rewrite(function, text), check() (stops where a
# rule took nothing) and clean_ram(out_dir) (ram.h without what the C no longer names): a board's registers as a
# layer's calls where the game writes them by name (SegaSonic's video_layer_rules.py). None: the C as it is
SOURCE_REWRITE = None
# the links between records (a halfword that holds an object's place) through accessors typed struct object *, and a
# record read as a player or an object without its address (object_links.py). Needs STATE and TYPED_POINTERS
OBJECT_LINKS = False
# the game's own types over the C of all its functions, after SOURCE_REWRITE: (texts, game.h, the functions called
# through slots) -> (game.h, counts); None keeps the types as they come
SOURCE_TYPES = None
# the widths and signedness of the written C (c_widths.py): {"keep": (ends of the files left as they are)}; None:
# the casts and the variables' types as they are written
C_WIDTHS = None
# Over the written C (c_outparams.py): {'structs': {function: {'name', 'comment'}}}: no copies of
# locals back into out parameters before each return.
C_OUT_PARAMS = None
# Over the written C (c_demand.py, c_idioms.py): {'keep': (files,)}: what no read takes goes; the shift helpers,
# counted loops and narrow negations are written as C's.
C_DEMAND = None
C_IDIOMS = None
SIGNATURE_RULES = None    # a module whose apply(out_dir) drops the parameters of registers (sig_rules.py)
AFTER_SIGNATURES = ()    # functions of the written C's folder, run after SIGNATURE_RULES
POINTER_RESULTS = None    # a regex of functions whose single result stays a pointer (their rules take it so)
C_PAIRS = None    # {member: "pair" | "low"}: longs over two 16-bit values written as those (c_pairs.py)
C_RANGES = None    # {"keep": files}: upper parts that are 0 by the values' ranges go (c_ranges.py)
C_SIGNS = None    # {"keep": files, "apart": files}: members and locals take the sign their reads want (c_signs.py)
# of those, the areas whose memory keeps 16-bit words in the host's order: a byte there sits at its lane of the
# word (BYTE_LANES, game/support.h)
LANE_AREAS = frozenset()
# The board's registers (a name of symbols.txt at an address of a device: the I/O chips, the interrupt controller,
# the mixer...) by their numbers, not their addresses: an enum DEVICE_ENUM of their names in address order, their
# addresses only in projection.c's DEVICE_TABLE, read and written through the runtime's device_read8(NAME),
# device_write8(NAME, value)...; where the code works a place out from one, DEVICE_ADDRESS(NAME) gives its address.
# False: each a #define of its address, read and written through io_read8(NAME)...
DEVICE_NUMBERS = False
DEVICE_ENUM, DEVICE_NONE, DEVICE_TABLE, DEVICE_ADDRESS = "board_register", "NO_REGISTER", "board_register_addresses", \
    "device_address"
DEVICE_READ, DEVICE_WRITE = "device_read", "device_write"
# The places of the board's devices the C keeps (device_places.py): a variable that holds a place in a device holds
# DEVICE_PLACE(DEVICE, offset), the device's number and the low half of its address (each device lies in one 64 KB page
# of the bus: a place's low half is its address's), and reaches it through device_read8_at(place),
# device_write32_at(place, value)...; a register's place is register_place(NAME). DEVICES: (start, size, name) of
# each device on the bus, in the order of their numbers (an enum DEVICE_PLACE_ENUM, from 1; the windows in
# projection.c's DEVICE_WINDOWS); DEVICE_UNITS: (base, shift) -> the first device of a run of them that a number picks
# as rotate(number, shift) | base (the screen's palette: (number << 19) | (number >> 13) | 0x600000), the next device
# the next number's. Off: the bus's addresses, io_read8(address)...
DEVICE_PLACES = False
DEVICES = ()
DEVICE_UNITS = {}
DEVICE_PLACE_ENUM, DEVICE_PLACE_NONE, DEVICE_WINDOWS = "board_device", "NO_DEVICE", "board_device_windows"
DEVICE_REGISTER_PLACE, DEVICE_READ_AT, DEVICE_WRITE_AT = "register_place", "device_read", "device_write"
# what holds a device's place in the C where the original holds the address (DEVICE_PLACES): "struct.member" of a
# record of the state (screen.mixer) or "object.family.member" (object.route_map.sea_colour_address), a 32-bit field
# whose bytes the generated projection makes the address for the state's hash (device_field_address) and back;
# "struct.member" of a kind of ROM_LINK_RECORDS (screen_hardware.mixer), a member the loader makes the place
# (ROM_MEMBER_DEVICE); or the name of a table of 32-bit values (route_map_sea_colour_addresses), an array the loader
# makes of the places (game_device_tables). 0 is none, as it is. Each read of one is a place where the C keeps one
# (device_places.py), each store into a field one; anything else stops the decompile. Empty: none
DEVICE_FIELDS = frozenset()
# context registers whose global variable holds a device's place where the original holds its address
# (DEVICE_PLACES): a write of a device's address into it, or a callee's place handed back into it, is the place, where
# every way from it reaches no read of the global but a call's argument a place goes to (device_places.GlobalPlaces:
# OutRunners' EEPROM port, which eeprom_begin hands back into R12, and the network check's link board); the end of a
# function, a task's switch, and a function where the register is the global too only take it on. Any other read
# it may reach stops the decompile. Empty: none
CONTEXT_PLACES = frozenset()
# context registers whose global variable's reads are the number of the board's it holds where every way to the read,
# as the C has it, brings one (context_constants.py: the network check's R12, the link board at 0x800000, which it and
# the functions it calls reach their places from). Empty: off
CONTEXT_CONSTANTS = frozenset()
# the names the game's support header gives the board's plain memories' places (VIDEO_RAM, TEXT_LAYER): what
# noise_report.py's board_places counts besides ram.h's
BOARD_PLACE_NAMES = ()
# (address, member, structure, count) of the blocks inside the areas of BOARD_AREAS, as STATE_BLOCKS' in the state:
# the C reaches them through their area's pointer (shared->screen_sound_pages[1].command). A block whose structure is
# an "elements" kind of symbols.txt is an array of those values (board_arrays: video->text_layer[...])
BOARD_BLOCKS = ()
# member of an area of BOARD_AREAS ("shared->screen_sound_pages") -> the runtime's own variable the C uses in its place
# (sound_screens), with the header that has it: what the game asks another program of the board for, which in the C is a
# call for that program's module and no place of a memory (board_outside.py). Empty: none
BOARD_OUTSIDE = {}
# function of the program -> the ones only it calls: the board's own tests, of chips the C has none of. The runtime
# defines the first (runtime/src/game.c), src/ has neither it nor the others. Empty: none
BOARD_TESTS = {}
# the suffixes of a function's copies, one for each screen ("_screen_1", "_screen_2"): the sound program's C without the
# original's time writes the copies as one function that takes the screen's number (z80/screens.py). Needs STATE_OWN.
# Empty: a function for each copy
STATE_SCREEN_TWINS = ()
# (the prefixes of the state's members of each screen, the record they make, its array): each screen's members as its
# record (sound->midi_screens[1].midi_read for sound->screen_2_midi_read; z80/screens.py). Needs STATE_OWN. Empty: none
STATE_SCREEN_MEMBERS = ()
# function of STATE_SCREEN_TWINS (its name without the suffix) -> [(line of screen 1's copy, line of screen 2's, the
# line of the one function)]: what the copies have different that screens.py's rules do not take. Empty: none
STATE_SCREEN_LINES = {}
# function of STATE_SCREEN_TWINS (its name without the suffix) -> the comment of the one function. Every one has one
STATE_SCREEN_COMMENTS = {}
# function of the sound program -> how many of its runs of shifts and rotations through the carry the C writes as the
# shifts of its bytes they are (z80/carries.py: the 16-bit value of a pair shifted a bit at a time, bits taken apart by
# rotations). Needs STATE_OWN. Empty: the carries as the Z80 has them
STATE_CARRY_RUNS = {}
# the sound program's function that multiplies by shifts and adds (eight rounds of ADD HL,HL and ADD HL,DE: the high
# byte of one pair by the low byte of the other) -> its comment as the product of two bytes it is written as, its callers
# handing it the bytes (z80/products.py). Needs STATE_OWN. Empty: none
STATE_PRODUCTS = {}
# function of the sound program -> its locals that are copies the Z80 keeps of another local's register across code that
# needs it (PUSH and POP), read as that local (z80/copies.py). Needs STATE_OWN. Empty: the copies as the Z80 keeps them
STATE_KEPT_COPIES = {}
# step 9, r9b: (function, copy) pairs of STATE_KEPT_COPIES' whose check reads a switch's case bodies as paths of their
# own: the local may change in a body after its last read there while later bodies give the copy back (z80/copies.py:
# OutRunners' playlist_command, saved_playlist). Needs STATE_OWN. Empty: one line of statements, as before
STATE_KEPT_COPY_CASES = frozenset()
# step 9 (v9h): the reads of a device's places the C prints as a layer's calls: a device of DEVICES -> {"read8_at",
# "read16_at" or "read32_at": the call, with the place as its one argument} (OutRunners' tile pages:
# video_tile_byte_at, the bytes the unpacker copies a match from); refused where a place may be in devices of which
# some have no call or whose calls differ (device_reads.py). Empty: none
DEVICE_READ_CALLS = {}
# step 9 (v9h): the functions where an assignment that moves an offset by a device's place (copy_source +=
# destination) starts a variable of its own, the place, which device_places.py then keeps as one (device_offsets.py);
# refused where a function of it moves no offset so. Empty: none
DEVICE_OFFSET_PLACES = frozenset()
# step 9 (v9h): a device of DEVICES that lies inside an area of BOARD_AREAS -> the functions where its constant
# addresses are its places (OutRunners' tile pages, the video RAM's first 0x18000 bytes: the unpacker's and the road
# tiles' functions); everywhere else such an address is the area's (device_scopes.py). Empty: every device's
# constant addresses are its places everywhere
DEVICE_SCOPES = {}
# step 9 (v9h): a function -> the devices of DEVICES (a tuple) the places its parameters hold are in, for the calls of
# DEVICE_CALLS and DEVICE_READ_CALLS its writes and reads at them are (OutRunners' unpack: the tile pages its callers
# give it); without it such a place's device is untold and the write stays the device's (device_scopes.py).
# Empty: none
DEVICE_PARAMETERS = {}
# step 9 (v9h): (function, the name of a stack slot of it) whose stores all keep a pointer into an array of plain
# values (an elements kind: OutRunners' road_surface_lines' scroll_bottom, into the line scroll table): the slot is
# that pointer in the C, and a value at whole elements from it that element (slot_elements.py); refused where the
# slot keeps no such pointer or is read as a number. Empty: a stack slot holds a link to a record only
SLOT_ELEMENT_POINTERS = frozenset()
# step 9, t9: an "elements" kind of an array of BOARD_BLOCKS whose values are the text layer's cells (OutRunners'
# text_layer_cells) -> {"call": the layer's call a store of a cell becomes (video_text: the cell, its character, its
# colour), "functions": the functions whose stores into cells all become it, "shift": the colour's first bit in the
# chip's halfword}: the C passes the character and the colour apart, and a variable that held the packed value holds the
# character (text_cells.py). Empty: none
TEXT_CELL_CALLS = {}
# step 9, r9c: "object.FAMILY.MEMBER" -> (host member, the links' structure, the object's member they go through,
# the setter, the walker): a family's array of halfword pairs, each the low half of the address of a record of the
# state in the object's own 64 KB page (0: none) and a number. The C keeps the links in the family's host part, one
# pointer a pair; the projection writes their low halves, the way back takes the page from the object's address
# (pair_links.py: OutRunners' turntable_scenery item_places, each item's previous_place and flags). Empty: none
STATE_PAIR_LINKS = {}
# step 9, r9c: functions whose runs of lines that copy every byte of a record from another of its structure, field by
# field, several fields at once (AS32) or through a temporary, are one assignment of the record (whole_copies.py:
# OutRunners' player_car_project_road, a projected segment copied from the one before). Empty: none
STATE_WHOLE_RECORD_COPIES = frozenset()
# step 9, r9c: function -> (its parameter, a record of the state's, the new parameter's name): the parameter is an
# offset into game->RECORD that every caller gives as a constant, and the function reads and writes only the value
# there (AT8(game->eeprom, setting_offset)): it takes a pointer to that value instead, each caller the member's
# address (offset_params.py: OutRunners' test_mode_coin_assignments_step_value, a coin setting by its place in the
# settings). Empty: none
STATE_OFFSET_PARAMETERS = {}
# step 9, v9i: "object.family.member" of an object family's field that is an array of 32-bit values, each a device's
# place -> the elements kind of the pointers the code walks it with, or None: each element, and each value such a
# pointer reaches, is what a field of DEVICE_FIELDS is (device_arrays.py: OutRunners' road_tiles_change source_pages
# and target_pages, the tile pages it copies from and to, through tile_page_places). Empty: none
DEVICE_FIELD_ARRAYS = {}
# step 9, v9i: function -> the layer's call that a move of halfwords between two places of devices in it is,
# call(to, from, count), the ends it leaves that the code reads the places on by the count (device_moves.py:
# OutRunners' road_tiles_change_update, video_tile_halfwords_move); refused where such a function moves into a place
# from what is no place, or moves nothing so. Empty: none
DEVICE_MOVES = {}
# step 9, v9i: function -> the layer's call that a copy in it of a whole record of the board's (BOARD_STRUCTS) from a
# link of RAM_FIELDS to a record of the state's of its size is, call(record, link) (draw_copies.py: OutRunners'
# draw_object_command, crest_clip's clip command into the sprite list, video_sprite_command); refused where such a
# function moves anything else, or copies nothing so. Empty: none
DRAW_RECORD_COPIES = {}
# step 9, v9i: function -> the one family whose handlers reach it, in the projection's walk over what each handler of
# the code table calls (family_callees.py: OutRunners' draw_object_command, which draw_object picks by the object's
# draw mode, run only by crest_clip's objects); refused where the name is no function's, the family holds no field of
# ROM_FIELDS or RAM_FIELDS, the function calls another, or no handler of that family reaches it. Empty: none
FAMILY_CALLEES = {}
# step 9, t9b: function -> "struct.field": a field of the state the function keeps a number of bytes in, and adds to the
# address of a value of an array of the board's areas (OutRunners' kanji_text_viewer_update: its cursor's cell,
# 31F500 + object x); where every store of the field in the function is a small constant or the field moved by a
# constant, each a whole number of the array's values, the pointer is the value that many values on
# (&video->text_layer[TEXT_CELL(0, 10) + current_object->x / 2u], field_counts.py). Empty: none
BOARD_ARRAY_FIELD_COUNTS = {}
# step 9, r9d: privileged registers of the V70's, of 1-4 (the stack pointers of privilege levels 0-3, L0SP-L3SP), whose
# loads of a constant print nothing: the stacks of the levels the program never runs at, which nothing reads back (no
# STPR) and the C does not have (task_places.py: OutRunners' boot gives levels 1-3 the stack 210000). Empty: none
LEVEL_STACK_LOADS = frozenset()
# step 9, r9d: the state's variables where the original keeps the waiting task's stack pointers, which no C reads: a
# store of a constant into one after the function's task_start() prints nothing, as the runtime starts the new task
# from task_start (task_places.py: OutRunners' boot and second_task, the second task's first frame at 21FF84 and its
# stack at 21F800). Empty: none
TASK_START_PLACES = frozenset()
# step 9, r9d: registers the program shares (of signatures.CONTEXT) no function's C names, which table.c and game.h do
# not declare and game_context[] does not hold (task_places.py: OutRunners' R32, the stack pointer, 21F400 after boot,
# as no function keeps its stack in memory). Empty: none
CONTEXT_LEFT_OUT = frozenset()
# step 9, r9d: "KIND.MEMBER" of STATE_BYTE_MEMBERS -> the state's variable at the start of its page: the loader's row
# gives the page as that variable's offset in the state (offsetof(struct game, VARIABLE)), not as the page's address,
# and the loader puts the pointer there from game's start (ROM_MEMBER_STATE_BYTE; task_places.py checks the variable
# is the one at the page: OutRunners' output_test_output.variable, 20E000, waiting_task_frame). Empty: none
STATE_BYTE_PAGES = {}
# step 9, r9e: function -> (register, offset): the halfword at offset[register], a state record's, that the function
# loads into a register's low half, changes the low byte of alone and stores back, whose high byte nothing else reads:
# the load and the store are of the byte (the record's byte member there, symbols.txt), the register takes it
# zero-extended (low_bytes.py: OutRunners' west_east_panel_update's colour_count and route_map_direction_sign_show's
# colour_timer, at 10[R20]). Empty: none
STATE_LOW_BYTES = {}
# step 9, v9j: functions that take a 32-bit value of a native record of one 32-bit value (a 24-bit link with a byte on
# top, symbols.txt's top lines) apart by other masks than the emitter's: the link as the value less its top byte
# (word ^ (word & 0xFF000000)), the byte on top brought down (byte_swap(word & 0xFF000000)) and the value's sign as
# the byte's (word_reads.py: OutRunners' unpack_tile_pages, queue_tile_pages: entry->packed, entry->page). Empty: none
WORD_RECORD_READS = frozenset()
# step 9, v9j: "object.FAMILY.member" -> (kind, elements, functions): an array of an object family's 32-bit values, each
# an entry of a kind of native record of one 32-bit value (a link with a byte on top, of ROM_LINK_RECORDS), that the
# family puts together itself and hands where the program's lists of the kind go: kept as records of the kind in its
# host part, the pointers of the elements kind that walk it pointers to the records, the stores of an entry's value
# with a number's top byte or (in the functions named, where the number is below 0x100) its bytes the other way round on
# top the records' two members, and the projection writing the original's words (word_arrays.py: OutRunners'
# race_background.page_list and ranking_background.page_list, lists of tile pages). Empty: none
WORD_RECORD_ARRAYS = {}
# step 9, v9j: True: a place of a device the C keeps (DEVICE_PLACES) with its low halfword replaced by a number of 16
# bits, (place & 0xFFFF0000) | offset, is the place at that offset in the same device, PLACE_AT(place, offset)
# (game/support.h: a place's high half is its device's number, so the same number), not LINKED(place, offset), the
# macro of an object's link into a page of work RAM (OutRunners' upload_palette_list: palette_address = PLACE_AT(
# palette_address, entry->place), a colour block's place in the screen's palette). One the option takes nowhere
# stops the decompile. Off: LINKED(place, offset)
DEVICE_LINKED_PLACES = False
# step 9, v9k: "STRUCT.MEMBER" (a field of ROM_FLAGS) -> the kind, one of ROM_LINK_RECORDS and of ROM_ANY's kinds of
# the field's structure, its link leads to where all the field's bits are set: ROM_ANY lets that kind be a native
# record, and the projection's way back from the queue's bytes takes such a link as the native record at the address
# (queue_kinds.py: OutRunners' palette_upload.colour_record, a palette_block_list with bit 31). Empty: none
QUEUE_FLAG_KINDS = {}
# step 9, v9k: "STRUCT.MEMBER": a 16-bit value of a kind of ROM_LINK_RECORDS with another right after it, which the
# code reads together as one 32-bit value: the read is the two members ORed, as the C read them in place
# (native_halves.py: OutRunners' palette_block_list.length, with length_high, upload_palette_list). An entry no read
# takes stops the decompile. Empty: such a read of a native record stops the decompile
NATIVE_HALF_READS = frozenset()
# step 9, v9k: "object.FAMILY.FIELD" -> (host member, kind): the family's bytes from FIELD on hold a record of a kind of
# ROM_LINK_RECORDS with its records after it, and one of those, as the family's fields (one for each member): kept as
# that record and its entry in the family's host part, struct { struct KIND list; struct ENTRY entry; } MEMBER, the
# functions' stores into those fields the record's members, the hand-off of its address &host_of(object)->FAMILY.
# MEMBER.list, the projection writing the original's bytes from it and taking them back, and the queue of uploads
# (QUEUE_FLAG_KINDS) its address from it and back (host_records.py: OutRunners' palette_fade upload record at 28,
# start_palette_fade, palette_fade_step). A record no function writes or hands, or a field of it any line reaches
# otherwise, stops the decompile. Empty: none
HOST_RECORD_LISTS = {}
# step 9, t9c: functions that return (their one result) the register a handback line types as a pointer into an array of
# the board's areas, which they take as their parameter of that kind and move along it: the result is that pointer too
# (handback_returns.py: OutRunners' test_mode_draw_minutes_seconds, the next line's cell, since its callers read
# nothing else it leaves); refused where the function hands back more than that one value, has no such handback line,
# or returns anything but its parameter's variable. Empty: such a result is the number the original returns
HANDBACK_RETURNS = frozenset()
# step 9, t9c: function -> the registers whose high half (bits 16-31) it takes in but shifts out before that half meets
# anything (OutRunners' test_mode_draw_count: R1 << 8, twice, before the byte swap that hands the digits' colour on):
# that half is no input of it and starts at 0, so the callers that write only R1's low half before calling it hand
# nothing down from an earlier call's leftover (signatures.provided_inputs). Refused where the function is no
# function, does not read that half, or takes nothing else of the register (an "unread" line says that). Empty: none
DROPPED_HIGH_HALVES = {}
# step 9, r9f: functions whose partial writes of a register ("R = (R & keep) | rest") that nothing after reads the
# written part of, while something reads the kept part, go: the register keeps its value (dead_parts.py, needs.py's
# bits with a shift by a constant and a comparison of the sign exact: OutRunners' entry_traffic_car_drive, the spin
# chance's "and.b #7F" on the random number's low byte, of which only the sign is read after). Refused where such a
# function has no such write. Empty: none
DEAD_WRITTEN_PARTS = frozenset()
# step 9, t9d: function -> {register: kind} of the parameters through which the callers hand a function of
# TEXT_CELL_CALLS the colour of the cells it writes as the chip's attribute byte (the colour above the character's ninth
# bit): "colour", one attribute byte in the register's low byte (OutRunners' test_mode_draw_number: (colour << 8) |
# '0'), "colours", two in its two low bytes (test_mode_draw_count: the S's in the low one, the digits' in the second,
# handed on to test_mode_draw_number), "attribute", a register that is no parameter, in which the function makes
# attribute bytes itself (test_mode_draw_texts: ~code << 8, its colour kept in a variable). The C passes the colour
# itself: each caller's constant halved, byte by byte, its ninth bit 0; the function writes its cells with the colour
# apart (the layer's call), a "colours" one where the bytes of a value give it (cell_params.py). Refused where a caller
# hands anything but such a constant, the function's own parameter of the kind, or a byte of a "colours" parameter,
# where the constant has the ninth bit set, or where the function reads the parameter otherwise. Empty: the attribute
# byte as the original passes it
CELL_PARAMETERS = {}
# step 9, t9e: "KIND.MEMBER" -> (characters, colours): KIND a kind of ROM_LINK_RECORDS whose records are two cells of the
# text layer and nothing else, MEMBER those two (u16[2], the chip's halfwords): the loader makes them two arrays of two,
# the characters and the colours (ROM_MEMBER_CELL_BITS, by TEXT_CELL_CALLS' shift), and a store of 32 bits of a whole
# record from a table of them by a number into two cells, in a function of TEXT_CELL_CALLS, is the layer's call for each
# (cell_records.py: OutRunners' input and output tests' On and Off, text_cell_pair). Refused where the member is no
# such two cells, a record of the kind is read otherwise, or an entry's records go into no cells. Empty: none
CELL_RECORDS = {}
# step 9, t9f: function -> register whose low byte a loop of the text layer's cells replaces with a character, the part
# above it kept (the character's ninth bit, or the cell's colour): a write of the register's own byte plus a constant
# that carries nothing out of the byte is the add of the whole register (test_mode_draw_hex_number's 'A'-'F' step),
# the others a register of their own, the character's byte, which the C or-s with what the register keeps where the
# whole value is read (character_high | character); a store of a register 0 on every way to it stores 0
# (cell_bytes.py). Refused where the register's kept part may hold a byte, is read inside the byte, or is read whole by
# a call or the way out, or comes from a call or a parameter of another kind than CELL_PARAMETERS' "cell". Empty: the
# partial write, r = (r & ~0xFFu) | byte
CELL_CHARACTER_BYTES = {}
# step 9, t9f: function -> (cell register, colour register): the function takes a whole text cell in the first
# register (character and colour), copies it into a loop's register, stores the copy into cells and steps it by whole
# colours (+ 0x200 a column); its callers hand a constant cell. Taken as two parameters: the character in the first
# register, the colour in the second (one more of the function's signature), the loop's copy the character alone and
# its step a colour's (column_colour++), each store the layer's call (cell_pairs.py). Refused where a caller's cell is
# no constant only the call reads, the colour register is one the function or a caller uses, or the cell is read,
# written or stepped otherwise. Empty: the cell handed whole, its loop + 0x200
CELL_PAIR_PARAMETERS = {}
# step 9, r9g: "struct.member" -> the bits its values may have (each element's, for an array): checked after the typing
# at every store into the member and every move that reaches it, the program's whole (field_values.py); a load of the
# member has those bits there. Refused where a store or a move may put other bits in, or where the census cannot tell
# what a store or a move reaches. Empty: none
FIELD_VALUES = {}
# step 9, r9g: "struct.member" of FIELD_VALUES -> the functions that take it back from outside the state, where the
# program put it from the same member: a device another cabinet's program wrote it into (OutRunners' link race records:
# link_copy_records_in) or a memory of the board's it wrote it into before (the bookkeeping's course records:
# network_check_result); taken as the member's value where the program has a store of the member's load into a device
# or a move of the member out of the state's records. Refused where a function takes nothing so, or nothing puts the
# member out. Empty: none
FIELD_VALUE_SOURCES = {}
# step 9, r9g: functions in which a partial write (x & ~M) | zext(trunc(x) + y) becomes x + zext(y) where FIELD_VALUES'
# bits show the largest x & M plus the largest y within M (OutRunners' race_background_update: the stage times two plus
# the branch). Refused where such a function folds nothing. Empty: none
FIELD_VALUE_FOLDS = frozenset()
# step 9, t9g: function -> (register, low half's register, high half's register): the function takes two 16-bit values
# packed in the register (OutRunners' draw_text_sprites and draw_text_at, a text's place, y | x << 16 and x | y << 16),
# one of the two the register itself. Taken as two parameters, the register's and one more of the function's signature
# (named by symbols.txt's param lines, printed right after it), each half in its own; the callers hand the halves apart,
# and a swap of the halves ("rot #16") is the two registers read the other way (packed_places.py). Refused where the
# other register is one the function or a caller of it uses or a function a caller calls writes, or the register is no
# parameter of the function's. Empty: the place packed in one register
PACKED_PLACE_PARAMS = {}
# step 9, t9h: kind of TEXT_CELL_CALLS -> {"shows": call, "character": call}: in a function of TEXT_CELL_CALLS, a load of
# a cell the rule's calls do not take is the layer's read call: its 16 bits compared with 0 the "shows" call (not 0 when
# the cell shows something), its byte at its own address (or its bits cut to 9 or fewer) the "character" call
# (cell_reads.py). Refused where such a load is read otherwise, or a call is never written. Empty: the cell's word read
CELL_WORD_READS = {}
# step 9, t9h: kind of an array of BOARD_BLOCKS -> {"call": the layer's call that takes a cell's word, "functions":
# {function: reason}}: the functions whose cells stay the board's words, not translated (an unused one whose values
# cannot be told apart, the arcade's own), each 16-bit store into a cell there the call (cell_place, word)
# (cell_words.py). Refused where such a function reads a cell, stores another width, is TEXT_CELL_CALLS', is called
# while its reason says it is unused, or has no store the call takes. Empty: the stores as the C has them
TEXT_CELL_WORDS = {}
# step 9, t9h: fill functions of TEXT_CELL_CALLS whose fills of cells the C writes with a literal constant (R26 set once
# before a loop of fills: no definition the variables' map gives the fill) of no colour: the layer's fill call
# (cell_fills.py). Refused where such a fill's value is no constant of no colour, or a function takes none. Empty: none
CONSTANT_CELL_FILLS = frozenset()
# step 9, t9h: kind of an array of BOARD_BLOCKS, an entry of TEXT_CELL_CALLS -> STRUCT: its values are struct STRUCT, the
# layer's own record of a cell (the runtime declares it), not the chip's halfwords: the array's member, the pointers
# into it and the tables of links into it take that type (pointers.element_ctype); a cell the C would still read or
# write as its word, or fill as halfwords, stops the decompile (cell_storage.py). Empty: none
TEXT_CELL_STORAGE = {}
# step 9, r9h: tables of the program's data (symbols.txt's table lines) whose reads take the bits of their elements in
# FIELD_VALUES' census: a read at the table's start plus an index (or through a register the same block set so) reads
# one of the elements the table's piece holds, from its start up to the next place symbols.txt names (the C reads each
# table as an asset of its own: a read past it is none the C can make). Refused where a name is no table, or no
# census's read takes it. Empty: none
FIELD_VALUE_DATA = frozenset()
# step 9, r9h: functions in which FIELD_VALUE_FOLDS' fold also takes the range a value has on the edges of the branches
# before it (value_ranges.py: intervals through the function's statements, narrowed by each branch's comparison).
# Refused where such a function folds nothing that the bits alone did not. Empty: none
VALUE_RANGE_FOLDS = frozenset()
# function of the sound program -> (its pointer to a pair, its pointer to a byte): it hands back one byte in both (the
# pair's low byte and A), written as a function that returns the byte (z80/handbacks.py). Needs STATE_OWN. Empty: none
STATE_BYTE_HANDBACKS = {}
# function of the sound program -> (its pointers that hand back what the caller gave, as far as the caller reads it,
# or the one value that changes; its comment or None): those pointers gone, a pair's high byte handed as a byte, the
# changed value returned (z80/handbacks.py). Needs STATE_OWN. Empty: none
STATE_POINTER_HANDBACKS = {}
# function of the sound program -> how many sums on a pair's high byte kept in 16 bits ((p & 0xFF) | (uint8_t)(k + (p >>
# 8)) << 8: p + (k << 8)) and bytes taken through a high byte and back it has, written as what they are on the value
# (z80/high_bytes.py). Needs STATE_OWN. Empty: the bytes as the Z80 handles them
STATE_HIGH_BYTES = {}
# function of the sound program -> (a 16-bit local or parameter that holds two bytes, the high byte's name, the low
# byte's name, None for a local or the function's comment for a parameter): the pair written as its two bytes, a
# parameter's callers handing both (z80/high_bytes.py). Needs STATE_OWN. Empty: none
STATE_PAIR_SPLITS = {}
# the kinds of what the Z80's code leaves in the sound program's C that it does not need, taken out (z80/leftovers.py:
# same_type_casts, unread_locals, empty_branches). Needs STATE_OWN. Empty: none
STATE_LEFTOVERS = frozenset()
# step 9, r9d: function of the sound program -> a name: its carry of a shift tested once after it (carry = x & 1u;
# x = x >> 1; if (carry == 0u)) as a condition of that name, set from x before the shift (z80/carry_tests.py:
# OutRunners' play_midi_message, the bend's sign, bend_down). Needs STATE_OWN. Empty: none
STATE_CARRY_TESTS = {}
# the records of another structure that follow a record of the sound program's data, read through the record's
# flexible member ('field STRUCT OFFSET NAME STRUCT2[]': instrument->splits[n], z80/emit.record_arrays). False: the
# record is read alone, and what follows it as more records of its own kind
STATE_RECORD_ARRAYS = False
# function -> (pointer, walker): its walk of a pointer over the records that follow a record (STATE_RECORD_ARRAYS) read
# through a pointer of its own to those records (z80/record_walks.py: split = instrument->splits). Empty: none
STATE_RECORD_WALKS = {}
# step 9 (v9): blocks of BOARD_BLOCKS that are records (a structure of symbols.txt marked board, not an "elements"
# kind) whose records the C keeps pointers of the host's to and walks, as it does a structure of the state's: the
# sprite list's entries (sprites->entries, struct sprite_entry *sprite_entry, sprite_entry->x). Needs BOARD_POINTERS.
# Empty: none
BOARD_RECORD_ARRAYS = frozenset()
# step 9 (v9): a kind of BOARD_RECORD_ARRAYS -> {a number of records: its name}: how the C writes the record that many
# on from the one a pointer is at (sprite_entry[SPRITE_HALFWAY].x, the halfway copy of the list's entry). Empty: the number
BOARD_RECORD_DISTANCES = {}
record_arrays_used = set()       # (the members of BOARD_RECORD_ARRAYS the C writes as records: decompile.py's guard)
record_distances_used = set()    # (the (kind, number) of BOARD_RECORD_DISTANCES the C names: decompile.py's guard)
# step 9 (v9b): a device of DEVICES -> {a helper that writes it: the call of a layer's the C prints in its place, with the
# same arguments}: what the game hands the layer (a colour, a mixer's settings, the sprite chip's mode), whose back-end
# writes the device (device_calls.py). The helpers: write8/16/32 (a register by its name), write8/16/32_at,
# set_/move_bytes/halfwords[_backward]_at, copy_values_at, copy_table[_backward]_at (at a place of it). Empty: none
DEVICE_CALLS = {}
# step 9 (v9b): a field of DEVICE_FIELDS -> the device of DEVICE_CALLS, or a tuple of them, the places it holds may be in
# (the screen's palette_ram: PALETTE_1 or PALETTE_2), whose calls take the writes at those places. Empty: none
DEVICE_CALL_FIELDS = {}
# step 9 (v9b): a kind of BOARD_RECORD_ARRAYS -> {"field": the "struct.member" that holds a link to one of its records
# (the sprite list's depth layers' heads, depth_list.head), "jump": the call that writes a record's jump to a link (its
# first two fields), "copy_jump": the call that writes a halfway copy's jump to the copy of the group (the link plus the
# records of BOARD_RECORD_DISTANCES), "link": the call that gives the link to a record} (record_links.py). Empty: none
RECORD_LINKS = {}
# step 9 (v9c): a kind of BOARD_BLOCKS whose values are halfwords (the video's registers) -> {a role: the call of a
# layer's the C prints in place of that write}: write16, write32 (two values from the first), write8_high, write8_low
# (a byte of a value at a constant place), or16, and16 (a value or-ed or and-ed in place with a constant), copy (values
# one after the other from the game's or the program's) (block_calls.py). Empty: none
BLOCK_CALLS = {}
# step 9 (v9c): True: with BOARD_LINK_ADDRESSES, a 32-bit member of BOARD_LINK_MEMBERS may hold the whole address of a
# record of an array of BOARD_RECORD_ARRAYS (OutRunners' sprite_list_switch.list: 404000, a sprite list's first entry):
# the loader puts the pointer to the record there, and the C reads it as the pointer (chain_tail =
# sprite_list_switch->list, not pointer_to(sprite_list_switch->list)). Off: arrays of halfwords only
BOARD_RECORD_ADDRESSES = False
record_addresses_used = set()    # (the "kind.member" BOARD_RECORD_ADDRESSES takes: decompile.py's guard)
# step 9 (v9c): True: table.c's descriptors name an array of the board's areas by its number (enum board_array, ram.h:
# BOARD_ARRAY_text_layer...) where they held its addresses: a ROM_MEMBER_BOARD row's page, or its first and last
# addresses (the number in 'first', 'last' 0), a board link table's page. projection.c, the board's side, keeps each
# array's first and last addresses and the bytes of a value (game_board_arrays), which the loader reads; a number is
# below 0x10000, which no page of the board's memories is. Off: the addresses in table.c
BOARD_ARRAY_NUMBERS = False
board_array_numbers_used = set()    # (the members table.c names by number: decompile.py's guard)
# step 9 (v9d): a kind of BOARD_RECORD_ARRAYS (the sprite list's sprite_entry) -> {"call": the layer's call a record
# written whole in one block becomes (video_sprite), "functions": the functions whose records it takes, "image":
# {"field": the record's field written from the image record's member, "member": that "struct.member" (the program's
# record of an image, sprite_size_step.rom_offset): the call takes the image record}, "taken": {a field: the image
# record's member the field holds whole (not passed) or has or-ed in (passed without it)}, "or_ed": {a field: a
# "struct.member" read and or-ed into it, passed apart at the call's end}} (draw_calls.py). Empty: none
DRAW_CALLS = {}
# step 9 (v9f): a function that writes a sprite per character of a text (draw_text_sprites) -> {"call": the layer's call
# each entry becomes (video_text_sprite: entry, y, x, character, palette, screen's bit), "words", "size", "font": (the
# register that carries it, the program's table its callers load it from: the font's two command words, its size with
# the screen's bit or-ed into the high half, its place in the low half), "place", "palette", "character": registers,
# "entries": the registers of the entries it writes}: the entries' stores become the call before the data flow, so
# the font's registers leave the signature (text_sprites.py). Empty: none
TEXT_SPRITE_CALLS = {}
# step 9 (v9f): "KIND.MEMBER" of a kind of ROM_LINK_RECORDS, a 16-bit member that holds a jump word of a list of an
# array of BOARD_RECORD_ARRAYS (0x8000 | the number of the record it goes on at: sprite_list_switch.end_entry) -> (that
# array's member, "entries"; the layer's call a store of it into a record's first field becomes, "video_sprite_jump_to"):
# the loader puts the pointer to the record there (ROM_MEMBER_BOARD_JUMP), the C passes it to the call; any other read
# of it stops the decompile (board_jumps.py). Empty: none
BOARD_JUMP_MEMBERS = {}
# step 9 (v9g): a function that makes a sprite's words for its one caller and hands them back in registers (OutRunners'
# fork_branch_sprite: the image's size, place and bits or-ed into them) -> {"kind": a kind of DRAW_CALLS, "caller": the
# function that writes the records from them (fork_branch_draw), "image": the C name of the image record the maker hands
# back through a parameter of its own put first (p_sprite_image) and the caller keeps (sprite_image), "none": the layer's
# call for a record whose first two fields the caller clears (video_sprite_none), "results": {a result register: (the
# field its low half is, the field its high half is or None)}}: the maker hands back its words without the image's
# members (the high half alone in the low half), "held": the fields of DRAW_CALLS' taken members the image record
# holds whole and the maker leaves out of its results; the caller writes each record as DRAW_CALLS' call
# (draw_handed.py).
# Empty: none
DRAW_HANDED = {}
# step 9 (v9g): a function's name -> the register of its parameter that points at a record (OutRunners' draw_text: R19,
# a text record, which its callers give as records of other structures with the same members first: the state's
# time and name texts): the function takes the record's members as values instead, its body reads them by name, and
# each caller passes its own record's members; refused where the function may read its record after a store, a move
# or a call, writes it, or uses it otherwise than by its members (split_params.py). Empty: none
SPLIT_RECORD_PARAMS = {}
# step 9 (v9g): a table of the program's -> the call of the layer's its copy into records of BOARD_RECORD_ARRAYS is
# (OutRunners' sprite_ram_start_entries, the chip's start commands of the sprite lists: video_sprite_lists_start); the
# back-end copies the table; refused where the copy is not the whole table, upward, into records at a constant place
# (table_calls.py). Empty: none
TABLE_CALLS = {}


def board_array_named():
    """The members of the arrays of BOARD_BLOCKS table.c's descriptors may name (BOARD_ARRAY_NUMBERS), in their
    numbers' order (from 1)."""
    return sorted(set(BOARD_LINK_MEMBERS.values()) | set(BOARD_LINK_TABLES.values()))


def board_array_text(member, address):
    """table.c's C for the address 'address' of the array 'member' in a descriptor: its number with
    BOARD_ARRAY_NUMBERS, else the address."""
    if not BOARD_ARRAY_NUMBERS:
        return f"0x{address:08X}u"
    board_array_numbers_used.add(member)
    return f"BOARD_ARRAY_{member}"


# the folders of hand-written C (the runtime's, the ports') whose reads count with the decompile's: with it, ram.h
# declares and table.c loads only the program's plain tables some C reads, the others stay named in symbols.txt
# (read_tables.py). None: every table
READ_TABLES_ONLY = None
# the kinds of the program's records held whole inside native records (member OUTER NN NAME KIND[COUNT]: a coin
# chute's variants), themselves of ROM_LINK_RECORDS: the outer's struct holds the inner's native structs, and its
# descriptor the inner's members at each one's place (nested_records.py). Empty: a native record holds none
NESTED_LINK_RECORDS = frozenset()
# (function, "kind.member"): a temporary of the function's that holds the member, a link into the state of a record the
# loader makes native (an instruction's pointer in memory: insert_coin's inc.b [4[R19]]), is that pointer
# (link_temps.py). Empty: none
STATE_LINK_TEMPS = frozenset()
# "holder.member" -> "struct.member" of STATE_LOW_LINK_ARRAYS: the fields of RAM_FIELDS of the arrays' holder that hold
# the place of one of the arrays' entries (symbols.txt: a link to an elements kind of 16-bit values of the state's;
# object_area.list_first and list_end): the host part keeps a struct object ** into the array's host part, the
# projection writes the entry's address (list_cursors.py). Empty: none
STATE_LOW_LINK_CURSORS = {}
# step 9, r9: register -> (carriers, readers), function names: the one value of a scratch context register
# (signatures.SCRATCH_CONTEXT) one boundary function leaves to another is what the carriers hand back in it, and
# the readers read it where they start (OutRunners' R14: player_car_project_road's, road_surface_update's): the end
# of a boundary function that reaches no carrier through its calls leaves it to nothing (scratch_carriers.py).
# Empty: every boundary function's end leaves it to what runs next
SCRATCH_CARRIERS = {}
# step 9, r9: {struct: holder}: the records of a structure of RAM_FIELDS that live inside its holder's records (a
# structure of RAM_FIELDS too), each member of the holder an array of them or one alone (OutRunners' car_hit_box in
# the screen: car_hit_boxes, player_car_hit_box): their host parts members of the holder's (held_records.py). Empty:
# off (RAM_FIELDS refuses arrays of a structure: "arrays of struct ... are not supported")
HELD_RECORDS = {}
# step 9, r9: the RAM_FIELDS entries ("struct.member") whose 32-bit link sits 2 bytes past a multiple of 4
# (car_hit_box.racer_record, at 02): the V70 reads it there whole, and the native record is packed, so the C's member
# is there too (held_records.check_offsets). Empty: off (RAM_FIELDS refuses such a field: "... is no field of struct")
RAM_FIELDS_HALFWORD_OFFSETS = frozenset()
# step 9, r9: the structures of the state that a parameter of their kind (its param line's) may point at where the
# function neither reads through it nor moves it, as ROM_PARAM_KINDS' records (OutRunners' race: player_car_write_hit_box
# stores its race_copy record into car_hit_box.racer_record, a RAM field): a C pointer, the callers' pointers handed
# as they are (held_records.link_param_kind). Empty: off (the parameter is the address, address_of in the callers)
STATE_LINK_PARAM_KINDS = frozenset()
# step 9, r9: (function, structure): a variable of the function's own every definition of which is a call that returns
# a pointer to that structure of the state's, and that the function neither reads through nor moves, is that pointer
# (OutRunners' car_radio_show_title keeps start_song_title's object to store it in a RAM field; held_records.py).
# Empty: off (the variable is the address, address_of where it is set)
STATE_RESULT_LOCALS = frozenset()
# step 9, r9b: {structure: halfwords}: a move of a record's first halfwords to or from a value of an array of halfwords
# (move_halfwords(address_of(&race->state), address_of(&shared->bookkeeping[...]), 0x1Eu)) is STRUCT_from_halfwords or
# STRUCT_to_halfwords, projection.c's, field by field whatever the host's order (halfword_copies.py: OutRunners' link-up
# keeps the course records in a race record's state). Empty: off (the move by the addresses)
STATE_HALFWORD_COPIES = {}
# step 9, r9b: functions whose walk starts at a record's count and goes on into the array right after it
# (p = pointer_to(address_of(&race->racer_count)); n = p[0]; p++;): the count read by its name and the walk started at
# the array (count_heads.py: OutRunners' game_mode_play, racer_count and race_order). Empty: off (the walk by the count's
# address)
STATE_COUNT_HEADS = frozenset()
# the C keeps a pointer to a value of an array of BOARD_BLOCKS as a pointer of the host's (array_kinds)
BOARD_POINTERS = False
# an array of BOARD_BLOCKS (its member) -> how the C writes the number of one of its values: a function of the number
# that gives its C (OutRunners' text layer: TEXT_CELL(column, row)); a number in hexadecimal for the others
ARRAY_INDEXES = {}
# with BOARD_POINTERS, the helpers of the C over a pointer into an array of BOARD_BLOCKS: a fill of its halfwords as
# fill_halfwords(cell, count, value), the low half of its address as LINK_OF(video->text_layer, cell)
BOARD_ARRAY_HELPERS = False
# of the areas of BOARD_AREAS, those whose memory keeps one byte for each halfword of address, on its low lane (the
# link board's, 800000-800FFF, is s32_board.comm_ram[0x800]): an address's place in the area's bytes is half its
# offset. An array of BOARD_BLOCKS there is of bytes (an "elements" kind of 8 bits), a value every two addresses: a
# 16-bit write there keeps the value's low byte (link->bytes[n] = (uint8_t)value), a 16-bit read gives 0xFF00 and
# the byte ((0xFF00u | link->bytes[n])), and an odd address is no value of it (the bus reads FF there and drops a
# write: a name of symbols.txt there stays a register of the board)
HALF_AREAS = frozenset()
# the arrays of BOARD_BLOCKS (their members) whose values symbols.txt names: each name is the number of its value, in
# an enum of the array's (link->bytes[LINK_BOARD_ERROR]); without it a name inside an array stops the decompile
ARRAY_NAMES = frozenset()
# address -> name of the values of the arrays of ARRAY_NAMES that symbols.txt names (Memory fills it)
array_names = {}


def board_arrays():
    """The blocks of BOARD_BLOCKS that are arrays of plain values (their structure an "elements" kind)."""
    return tuple(block for block in BOARD_BLOCKS if block[2] in pointers.ELEMENTS)


def half_kind(kind):
    """True for an "elements" kind of the arrays of a memory of HALF_AREAS (a byte every two addresses)."""
    return any(block[2] == kind and hardware_area(block[0]) in HALF_AREAS for block in board_arrays())


def half_kinds():
    return frozenset(kind for kind in pointers.ELEMENTS if half_kind(kind))


def element_bytes(kind):
    """The bytes of the original's addresses a value of the "elements" kind 'kind' takes (pointers.ELEMENTS: u16,
    s32...): its own, and twice those in a memory of HALF_AREAS, where its byte is on the low lane of a halfword."""
    if kind not in pointers.ELEMENTS and kind in {block[2] for block in board_record_arrays()}:
        return pointers.STRUCTS[kind]    # (a record of BOARD_RECORD_ARRAYS: its size)
    own = int(re.search(r"[0-9]+", pointers.ELEMENTS[kind]).group()) // 8
    return own * 2 if half_kind(kind) else own


def array_access(address, bits):
    """(text, signed, True) for the value of 'bits' at the constant 'address' of an array of board_arrays(), as
    emit.py's places of memory; None for none."""
    found = array_value(address, bits)
    return (array_place(address, bits), pointers.ELEMENTS[found[2]].startswith("s"), True) if found else None


def array_kinds():
    """The "elements" kinds of the arrays of board_arrays() when BOARD_POINTERS: the C keeps a pointer to one of
    their values as a pointer of the host's (uint16_t *cell = &video->text_layer[...]); and the structures of the
    blocks of BOARD_RECORD_ARRAYS (struct sprite_entry *sprite_entry = &sprites->entries[...])."""
    if not BOARD_POINTERS:
        return frozenset()
    return frozenset(block[2] for block in board_arrays()) | frozenset(block[2] for block in board_record_arrays())


def board_record_arrays():
    """The blocks of BOARD_BLOCKS that BOARD_RECORD_ARRAYS names: arrays of records the C keeps pointers to."""
    return tuple(block for block in BOARD_BLOCKS if block[1] in BOARD_RECORD_ARRAYS)


def record_index(member, number, kind):
    """How the C writes the number of the record 'number' of the block 'member' of BOARD_RECORD_ARRAYS, of records of
    'kind': ARRAY_INDEXES' when it has the block (sprites->entries[SPRITE_LIST_1_A]); the number for any other block
    (another structure's member of the same name too), and for 0."""
    if number and member in ARRAY_INDEXES and any(block[1:3] == (member, kind) for block in board_record_arrays()):
        record_arrays_used.add(member)
        return ARRAY_INDEXES[member](number)
    return number


def record_array_place(address, length):
    """C for a pointer to the record of a block of BOARD_RECORD_ARRAYS that starts at 'address' when 'length' bytes from
    there lie inside the block (&sprites->entries[0], where a copy of a table of the program's data goes); else None."""
    for start, member, kind, count in board_record_arrays():
        size = pointers.STRUCTS[kind]
        if start <= address and address + length <= start + size * count and not (address - start) % size:
            record_arrays_used.add(member)
            return f"&{block_owner(start)}->{member}[{record_index(member, (address - start) // size, kind)}]"
    return None


def record_distance(kind, number):
    """C for 'number' records on from a pointer to a 'kind' of BOARD_RECORD_DISTANCES: a name of it, or a name plus the
    records past it (SPRITE_HALFWAY + 1); None where none fits."""
    for distance, name in sorted(BOARD_RECORD_DISTANCES.get(kind, {}).items(), reverse=True):
        if number == distance:
            record_distances_used.add((kind, distance))
            return name
        if 0 < number - distance < distance:
            record_distances_used.add((kind, distance))
            return f"{name} + {number - distance}"
    return None


def board_array_block(kind):
    """The block of board_arrays() or board_record_arrays() whose values are of 'kind'."""
    block = next(block for block in board_arrays() + board_record_arrays() if block[2] == kind)
    if block[1] in BOARD_RECORD_ARRAYS:
        record_arrays_used.add(block[1])    # (the C keeps a pointer to its records)
    return block


def all_blocks():
    """The blocks of the state (STATE_BLOCKS) and of the board's areas (BOARD_BLOCKS) that are records."""
    return tuple(STATE_BLOCKS) + tuple(block for block in BOARD_BLOCKS if block[2] not in pointers.ELEMENTS)


def array_value(address, bits=None):
    """(start, member, kind, count, number) of the value at 'address' of an array of board_arrays(), of 'bits' bits
    when given; None where no value of one starts there."""
    for start, member, kind, count in board_arrays():
        size = element_bytes(kind)
        # (a byte of a memory of HALF_AREAS: read or written as its halfword too)
        widths = (8, 16) if half_kind(kind) else (size * 8,)
        if start <= address < start + size * count and not (address - start) % size \
                and (bits is None or bits in widths):
            return start, member, kind, count, (address - start) // size
    return None


def half_access(address, bits):
    """True for an access of 16 bits at the constant 'address' of a value of an array of a memory of HALF_AREAS (its
    byte, as the bus has it: the low byte written, 0xFF00 and the byte read)."""
    found = array_value(address, bits)
    return found is not None and bits == 16 and half_kind(found[2])


def array_parts(address, bits):
    """BOARD_ARRAY_PARTS: [(place, shift)] of the values of an array of board_arrays() of 16-bit values that an
    access of 'bits' bits at the constant 'address' is made of: a word, the two halfwords from 'address', the low one
    first (the V70 keeps a word so; both of the same array); a byte, the halfword it is in, its low byte at the
    halfword's address. None for any other access, or with BOARD_ARRAY_PARTS off."""
    if not BOARD_ARRAY_PARTS or address is None:
        return None
    found = array_value(address & ~1)
    if found is None or half_kind(found[2]) or element_bytes(found[2]) != 2:
        return None
    if bits == 32 and not address & 1:
        high = array_value(address + 2)
        if high is None or high[:4] != found[:4]:
            return None
        return [(array_place(address), 0), (array_place(address + 2), 16)]
    if bits == 8:
        return [(array_place(address & ~1), (address & 1) * 8)]
    return None


def array_place(address, bits=None):
    """C for the value at 'address' of an array of board_arrays() (video->text_layer[TEXT_CELL(24, 12)]), or None."""
    found = array_value(address, bits)
    if found is None:
        return None
    start, member, _kind, _count, number = found
    index = ARRAY_INDEXES[member](number) if member in ARRAY_INDEXES else array_names[address] \
        if address in array_names else f"0x{number:X}" if number > 9 else str(number)
    return f"{block_owner(start)}->{member}[{index}]"


def block_owner(address):
    """The pointer the C reaches the block at 'address' through: its area's (BOARD_AREAS) or the state's."""
    area = BOARD_AREAS.get(hardware_area(address))
    return area[0] if area is not None else STATE
TYPED_MOVES = False    # write a copy of a constant count as typed C when its ends are each one exact thing
TYPED_POINTERS = False # carry proven state pointers through local values
# the variables that only ever hold an object typed struct object * (object_types.py), each web of a register typed by
# its own (variables.WEBS_APART). Needs OBJECT_LINKS
OBJECT_TYPES = False
# registers that pass objects around, which a callee that makes none hands back as it found them. With WEBS_APART the
# value that comes back is a variable apart from the one that went in wherever the callee reads it only to hand it
# back, and object_types.py puts the two together again where their types are the same. Where they are not (a number
# went in, an object is read after), the number is taken as never read as that object: an assumption, not proved
OBJECT_LEFTOVERS = ()
# functions whose by-value object parameter is only handed back when they make none: no number goes in
OBJECT_ALLOCATORS = frozenset()
# functions object_types.py and WEBS_APART leave as they were
OBJECT_UNTYPED = frozenset()
# object_types.py once more on the finished C, after result_params.py: a number becomes struct object * only where
# every value that reaches it is one (an object, 0, a link, a slot of the free stack, a variable that qualifies)
OBJECT_STRICT = False
ZERO_BLOCK = None      # (start, end) of a block of zeros in the ROM: a copy from inside it is a memset
# write a string move out of the program's data from its table, never from its address (rom_copies.py): a fill (from
# ZERO_BLOCK), a structure's assignment, or a copy of the table's values; what is none of them stops the decompiler
ROM_COPIES = False
# a data label of the program ROM -> the structure of STATE_BLOCKS it is one record of, which the string moves copy
# over the state's whole (ROM_COPIES): const struct X NAME, a loaded table (OutRunners: game->eeprom =
# default_settings). Its assets have to lay it out by the structure's fields. Empty: none
ROM_STATE_RECORDS = {}
# the program ROM's table of the interrupts' handlers (its name: symbols.txt's table NAME[320] u32), whose address the
# program loads in the system base register: a table of functions' numbers (CODE_TABLES), which the C hands to the
# runtime (set_interrupt_table(NAME)). None: the register gets the table's address
INTERRUPT_TABLE = None
# The game's variables the C keeps in a structure of their own in the host's memory, reached through a pointer of
# this name (world->frame_count), instead of in STATE's: the ones HOST_VARIABLES names, which the code reaches only
# by name. STATE's structure keeps their places, where the generated HOST_project puts them (the state's hash,
# the routines that reach memory by its address) and HOST_unproject takes them back from. None: none
HOST = None
HOST_VARIABLES = frozenset()
# {function: (C expression, ...)} of its reads at another width than the value's (program_joins.py): each is written as
# the parts joined by shifts, through game/support.h's readers, which on a little-endian host are the plain reads. Empty:
# none
PROGRAM_JOINS = {}
# the structures ("STATE"'s name, "object", "player") a big-endian host declares mirrored where names share bytes at
# more than one width or place (host_order.py): a value and its halves, bytes and straddles then agree. Empty: none
STATE_HOST_ORDER = frozenset()
# {structure: {name: bits}} of the names read and written by their halves or bytes (state_split.py): they stay where
# they are. And {address expression: where} of what the C lays over the state (state_overlays.py). Empty: none
STATE_HOST_SPLIT = {}
STATE_OVERLAYS = {}
STATE_HOST_BLOCKS = ()
STATE_RECORD_UNIONS = {}
# the variables and parameters that only walk the program's data become const pointers (data_cursors.py, with
# ROM_ACCESSORS), but in the files of DATA_CURSORS_KEPT and in ROM_ACCESSORS_KEPT
DATA_CURSORS = False
# (function, pattern, replacement): regular expressions on a function's text as it is written, the last thing done;
# function None: every function
LAST_REWRITES = ()
# a word read, changed and written back by address whose mask stays inside one of its halfwords is done on that
# halfword (on a big-endian host the word is not the two halfwords the original holds); NARROW_RMW_BITS:
# {the names of the bit numbers the data keep below 16}. Done on the functions' text before LAST_REWRITES and
# on the written .c files before FINAL_REWRITES (some word operations take their form only there)
NARROW_RMW = False
NARROW_RMW_BITS = frozenset()
# (function, pattern, replacement) as LAST_REWRITES, on the written .c files after every pass over them; the
# function is the file's path under src/
FINAL_REWRITES = ()
DATA_CURSORS_KEPT = frozenset()
# data_cursors.py: a variable that stays a number but is given a place and handed at once gets a cursor of its own
DATA_CURSOR_SITES = False
# ... [(function or None, regular expression)] of expressions whose value is a place of the data (an entry of a table
# of addresses)
DATA_CURSOR_PLACES = ()
# ... {(function, parameter)} that take a place as a number: what is handed to them goes through address_of
DATA_CURSOR_NUMBERS = frozenset()
# ... the functions whose numbers are handed to a pointer's parameter through a pointer made at the call (beside those
# of the files of DATA_CURSORS_KEPT)
DATA_CURSOR_BOUNDS = frozenset()
# state_cursors.py: {name of an array or a value of the state: (its elements' type, the C of its first one's address)},
# and {name: the C of its address} of those pointer_to() reaches
STATE_CURSORS = {}

# pointers to the state's structures, the records of its arrays and the blocks it copies (state_cursors.py)
STATE_OBJECTS = {}
STATE_RECORDS = {}
STATE_COPIES = {}
# (function, pattern, replacement) on the functions' last text ("game.h": the prototypes)
TYPED_REWRITES = ()
# the passes over the finished tree: a function of the tree's folder that yields (name, counts)
TREE_PASSES = None
# overlay entries whose expressions those leave nowhere in the C
LAST_GONE = frozenset()
# a place in the data handed to a record's pointer gets the cast
RECORD_POINTER_CASTS = False
# rom_pointer(a table's number + an offset) is the table's pointer plus the offset (field_accessors.py)
ROM_POINTED = False
STATE_PLACES = {}
# ... those of them pointer_to() may reach with bytes added: their windows hold every byte reached (STATE_OVERLAYS)
STATE_PLACES_MOVED = frozenset()
# {name of the state: (the function that writes it, its member, the function's C)}: values whose write does something
# else (the protection's), set through the function and never stored by their member
STATE_WRITERS = {}
# the tables of the data whose records are reached by a field's unsigned count of bytes: by their pointer
ROM_RECORD_TABLES = frozenset()
# {a number compared with a field of the data's addresses: (the label after it, bytes from the label)}
ROM_PLACES = {}
# (function, parameter) a uint32_t * that only takes a result: data_cursors.py makes no pointer of what comes in
DATA_CURSOR_OUTPUTS = frozenset()
# the memory with places turned into named state (named_state.py): arrays of records declared over a hole of STATE's
# structure ((member, record, the structure it is the start of, offset, size, count)), the lists whose heads are an
# array of its ((member, NAME_ADDRESS)), the links between objects through object_from_link/link_of_object, and
# the functions' own rewrites (as PROGRAM_JOINS' pairs). Empty or False: none
STATE_PIECE_ARRAYS = ()
STATE_HEAD_ARRAYS = ()
OBJECT_LINK_PAIR = False
# link_tests.py: what the C asks of a link and puts in one, said of the objects or by name
LINK_TESTS = False
STATE_REWRITES = {}
# the state's structures (STATE_HOST_ORDER's and the pieces) also laid out for a processor that faults on a
# misaligned access, under the build's SONIC_NATURAL_LAYOUT (natural_layout.py)
STATE_NATURAL_LAYOUT = False
# links the natural layout keeps as struct object *, NULL for FFFF: {structure: (member, ...)}. The state's own are
# list heads; a record's is a list's link, whose halfword other names of the record keep (natural_layout.py,
# link_tests.py)
STATE_LINK_POINTERS = {}
# {a handler: the member a number stored in a pointer link's halfword of an object just given it is} (link_tests.py)
STATE_LINK_NUMBERS = {}
# {function: parameter} whose value the function never reads (dead_arguments.py)
DEAD_ARGUMENTS = {}
# the structures the C reads as one another (object_links.py's casts): one layout below the smallest's size
STATE_SAME_LAYOUT = ()
# ranges of a structure that stay in one piece under it, where a record of another kind is laid over them:
# {structure: ((offset, length), ...)}
STATE_NATURAL_HOLDS = {}
# arrays of blocks of structures declared over a hole of the state: (member, record, ((part, structure, count), ...),
# offset, stride, count)
STATE_BLOCK_ARRAYS = ()
# places a structure's pointer reaches with no structure declared there: {offset: (length, why)} (state_owners.py)
STATE_ADDRESS_BLOCKS = {}
# the generated functions whose body HOST_project and HOST_unproject bracket (they reach memory by its address)
HOST_SYNCED = frozenset()
# the walks over memory by its address that cross the places HOST's variables keep in STATE's structure, in a
# function that reaches them by name elsewhere (so its whole body cannot be bracketed): function -> the statements
# that start them, as the C sets the walk's pointer ("clear_address = &game->waiting_task_frame"). The loop that
# follows each (do ... while, at the statement's depth) is bracketed by HOST_ram_begin and HOST_ram_end, so what it
# writes reaches the host's variables too (OutRunners' clears of its variables, at the boot and after the test
# mode). Empty: none
HOST_SYNCED_WALKS = {}
# the state's structures the program also moves by halfwords in the V70's order, through a pointer that walks them
# (OutRunners' settings, to and from the EEPROM's 64 words): structure -> (the C for the one place it is at, {the
# function that walks it: its pointer}). projection.c gets STRUCT_halfword(record, place) and
# STRUCT_set_halfword(record, place, value), the halfword at that place as the V70 holds it, made of the fields
# there (the same bytes as the host's on a little-endian processor), and STRUCT_byte(record, place); in those
# functions a read or a store of POINTER[0] calls them, so the halfwords are the V70's on any processor. Empty: none
V70_ORDER_WALKS = {}
# a function that reads bytes through a parameter, which some of its callers point into a structure of
# V70_ORDER_WALKS (crc16: the settings, and the program's data elsewhere): function -> (the structure, the
# parameter that points to the bytes and the one that counts them, by their names in its C, the functions whose
# calls point it there). It gets a second form, FUNCTION_STRUCT(record, ...), which makes those bytes as the V70
# holds them (STRUCT_byte) and hands them to the function, and those functions call that form with the
# structure's one place first. Empty: none
V70_ORDER_FORMS = {}
# step 7, cells (fourth round): functions of V70_ORDER_WALKS whose walk takes the structure's halfwords by their number
# from its start, not by a moving pointer: function -> the number's name (OutRunners' EEPROM: its 64 words read and
# written by their number). From where the walk's pointer is made from the structure's place (POINTER =
# pointer_to(address_of(&PLACE))) on, it is the number, from 0, its step (POINTER++) the next halfword's, and its reads
# and stores STRUCT_halfword(&PLACE, NUMBER) and STRUCT_set_halfword(&PLACE, NUMBER, value), which take the number
# (every walk of the structure is one of these: the accessors are by number or by place). A function that is no walk
# of V70_ORDER_WALKS, a structure only some of whose walks are here, a pointer not made from the place once or used
# otherwise after it, or a name the function has, stops the decompile. Empty: none (by place)
V70_ORDER_INDEXES = {}
# the state's fields that hold the address of code: "struct.member" for a member of a record (struct object's
# handler), or the name of a HOST variable; the C keeps a function's number there (enum game_function, an index
# into game_functions[]) and the generated projection (src/projection.c) puts the address in its place for the
# state's hash. Empty: off
CODE_FIELDS = frozenset()
# True: a code field compared with a function's address is compared with its number (FUNCTION_name). Off: none
CODE_COMPARES = False
# True: where a function keeps its return address as data (needs_return_address), the callers' return addresses
# are numbers too (FUNCTION_SPAWNED_BY_caller, rows of the code table with no function), a stored number stays
# as it is (function_number gives a number back as it is) and the parameter is spawned_by. Off: none
CODE_RETURNS = False
# functions that add an offset of the program data's to a function's address and keep the sum: the constant is
# function_address(FUNCTION_name), which projection.c has. Empty: none
CODE_OFFSET_FUNCTIONS = frozenset()
# members of CODE_FIELDS ("object.handler") whose bytes keep the original's address and share it with what else the
# program stores there (a family's halfword over half of it): the C takes the function's number from them with
# STRUCT_MEMBER(pointer) and puts a function into them with STRUCT_set_MEMBER(pointer, FUNCTION_x), both written into
# projection.c; any other store or copy is of the bytes as they are. The projection leaves them alone. Empty: none
CODE_ACCESSORS = frozenset()
# True: table.c also describes the program's data for the game's loader (data_layout.py, data_layout.h): each loaded
# table's element type and count, and the fields of the data's structures with their links. Off: the registry only
DATA_LAYOUT = False
# True: rom_pointer(NAME_ADDRESS) of a loaded table is its pointer (NAME_data), with bytes added record_at(NAME_data,
# bytes). With LOADED_TABLES. Off: the address
TABLES_BY_NAME = False
# the fields of the state that hold the address of a place of the program's data, each with the C type of what it
# leads to ("object.animation": "struct frame_animation", "object.FAMILY.member", "player.member", "game.member"):
# the C reads and stores such a place through a generated pair, STRUCT_MEMBER(pointer) and STRUCT_set_MEMBER(pointer,
# place), over the bytes, which keep the original's address (field_accessors.py). With LOADED_TABLES. Empty: none
ROM_ACCESSORS = {}
# True: the copies of a function's statements the ways of writing it make keep pointers.py's notes of where the
# registers point, so that a variable that walks a record is a pointer in them too. Off: only with ROM fields, tables
# of links or STATE_WALK_HANDED
ROM_ACCESSORS_KEPT = ()    # (functions ROM_ACCESSORS leaves as they are)
ROM_OR_RAM = ()    # ((function, variable): a pointer whose address is not always the data's, read with data_at())
WALK_NOTES_COPIED = False
# the scoped fields of the state's objects that hold an address in the program ROM ("struct.family.member", a
# scoped field whose target is a ROM structure or elements kind): the C keeps a typed pointer for each in the
# object's host part (union object_host in struct HOST, reached with host_of(object)), and the generated projection
# puts the address the original holds into the object's bytes by the family of its handler. Needs HOST and
# CODE_FIELDS. Empty: off
ROM_FIELDS = frozenset()
# the fields of the state that hold the address of a place of the state: the start of one of its structures, an
# object, or a value of an array of them ("struct.member" for a structure with no families, OutRunners'
# screen.race_copy, the race record a screen shows; "object.FAMILY.member" for an object's, route_map.scroll_x_address,
# a copy of a video register): the C keeps a typed pointer in the host part, as for ROM_FIELDS'
# (host_of(screen)->race_copy->state.speed, not RACE(screen->race_copy)->state.speed), and the projection puts the
# address the original holds into its bytes; from them, a link is an exact address of the work RAM's state
# (anything else stays a number in the bytes, no pointer). A link some function reaches by its bytes stops the
# decompile. A temporary that reads one whole (the V70's double indirect addressing) is a pointer of its kind too.
# Needs ROM_FIELDS' machinery: HOST, CODE_FIELDS and at least one ROM field. Empty: off
RAM_FIELDS = frozenset()
# of RAM_FIELDS' "struct.member" entries, the 16-bit ones: a field that holds the low half of the address of a value of
# an array of the board's areas (memory.board_arrays), whose page is the one of a link of the record that holds the
# field's records into the same array: {"struct.member": the holder's member} (OutRunners' {"depth_list.tail":
# "sprite_list_last"}: a depth layer's sprite entry, in the page of its screen's sprite list). Its records are in an
# array inside a record of the state that has a host part (a RAM_FIELDS structure): their host parts are an array
# in that one's. Empty: none
BOARD_LINK_PAGES = {}
# step 7 (c): the 16-bit fields of an object family's (object.family.member, in RAM_FIELDS too) that hold the low half
# of the address of a record of the state in the object's own 64 KB page (a race car's riders keep their car so:
# LINKED(screen, rider_gesture.car)): the C keeps the pointer in the object's host part; the projection writes the low
# half of its address, the way back takes the page from the object's own address. Empty: none
STATE_LOW_LINKS = frozenset()
# step 7 (e): the "elements" kinds of the state's RAM (symbols.txt `elements NAME TYPE ram`) a parameter may point
# at: the C keeps it as a pointer to those values (uint8_t *text), as it keeps one to the values of an array of the
# board's areas, and what a caller gives it as one too. Empty: none
STATE_ELEMENT_PARAMS = frozenset()
# Step 7's ways of writing the C of the pointers into the arrays of the board's areas (BOARD_POINTERS) and of the
# state, each off unless the game's profile turns it on:
# two pointers into the same array compared as they are (if (host_of(screen)->sprite_list_limit <= sprite_entry)),
# not as the addresses they stand for
BOARD_POINTER_COMPARES = False
# a handback line of a pointer into an array that some ways back leave as it came in (a draw routine that passes the
# sprite entry on): the value that came in goes back there; where the function writes it, the typing of its
# variable (every definition a pointer of the kind) keeps a half written alone out
BOARD_PASSED_HANDBACKS = False
# a pointer into an array moved by a constant number of bytes is a pointer into the same array, at another place of a
# value (the entry past the screen's sprite_list_last: movea.b 10[C0[R25]], R10)
BOARD_PLACE_MOVES = False
# a call through a table of functions hands back in a register the kind of array every function it may call hands
# back there, by a handback line or as its result (draw_object's draw modes)
TABLE_CALL_HANDBACKS = False
# a pointer to a record of the state the original moves in its 64 KB page by a number of bytes
# ((p & 0xFFFF0000) | (uint16_t)(p + n)) that is a constant, or a variable of one, and whole records, where no
# record of the structure in the state leaves its page so: the pointer moved by records (depth_list + 1)
STATE_LINK_STEPS = False
# step 9: {function: (structure, address, count)}: the function walks the array of 'count' records of the structure at
# the address, one round of a loop a record and no more rounds than records (the claim, with its evidence beside the
# entry), from a member of each, moving in the record's 64 KB page as STATE_LINK_STEPS says: the pointer moved by a
# record (request + 1), though the move from the array's last one leaves the page (the original's comes round to the
# page's start: the walk's last value, which nothing reads, as the decompile checks). One that writes no move stops it
STATE_RECORD_WALKS = {}
# step 9: True: a variable every definition of which leaves it pointing at a value of the state's of a kind
# STATE_ELEMENT_PARAMS names is a pointer to them though the function reads nothing through it (it hands it to a call:
# time_to_text(time, time_text)). One that makes no variable a pointer stops the decompile. Off: a number
STATE_PASSED_ELEMENTS = False
# step 9: register -> (number, the functions that keep the number in it all along, through the calls they make): each
# read of it there is the number (OutRunners' network check: R12, the link board's 800000: link->bytes[2], not a place
# from a variable). That the calls leave it there is what the line says; that every call of one of them that reads it as
# it comes in is made with it is proved (decompiler/held_numbers.py). A function that reads none stops it. Empty: none
HELD_NUMBERS = {}
# step 9: the kinds of the state's records a variable that is only handed to calls is a pointer to in the same way
# (goal_actor_driver_start's rider, the sprays race_car_draw gives race_car_draw_spray). A kind no such variable points
# at stops the decompile. Empty: numbers, as before
STATE_PASSED_RECORDS = frozenset()
# step 9: True: the same for a record of the program ROM's (a link read into a variable that only goes into a field:
# traffic_car_start_convoy's record). Off: a number
ROM_PASSED_RECORDS = False
# step 9: {function: (register, the start of a 256-byte page of the state, the function that calls it
# with the register in the page, or None where it puts it there itself)}: the function replaces the low byte of the
# register, which points into the page wherever it does (page_walks.py checks it), by a place's number in it: the
# page's start plus the number (&game->eeprom.bytes[setting_places[0]]), and the test of the byte against 0 the pointer's
# against the page's start. One whose register may hold another page's place, or that replaces none, stops it
STATE_PAGE_WALKS = {}
# the low 16 bits of a pointer into an array shifted right, the step it is in from the array's start, where the
# array starts at a multiple of the step and the shifted start's low bits are 0 (the sprite chip's jump word:
# (uint16_t)(first_sprite - sprites->words) / 8u | 0x8000u, not (address_of(first_sprite) >> 4) | 0x8000u)
BOARD_STEP_NUMBERS = False
# a pointer moved from itself by a number or a variable said as a move of its own (depth_list++, cell += 3)
POINTER_SELF_MOVES = False
# An entry "global.NAME" of ROM_FIELDS is a variable of the state (a var, or a scoped global's name for it) whose
# target is a ROM structure or elements kind: the C keeps it as a typed pointer in struct HOST (HOST->NAME), and the
# projection puts the address into the variable's bytes.
# The ROM fields whose place holds a link at some times and a number at others (OutRunners' screen.lcd_scroll: the
# text it scrolls, then the count of spaces after it): entry of ROM_FIELDS -> the name symbols.txt gives the same
# place as a number (a member of the structure at the same offset, or the variable's own name). The link is the
# host part's pointer, the number the state's bytes under that name: a store of a link writes the pointer, a store
# of anything else the number and NULL to the pointer; a read as a pointer is the pointer's, a read as a number the
# bytes'; a test for 0 tests both (pointer == NULL && number == 0). The projection writes the pointer's address only
# when there is one, and takes the bytes back as a link when they hold an address of the program's data. Empty: off
ROM_MIXED = {}
# The objects' ROM fields ("object.FAMILY.MEMBER", of ROM_FIELDS) whose place the code also writes some other way,
# through a pointer it walks over it, once the link there has been used (OutRunners' sunset_fade.fade_list: the
# fades the code lists before it reach it with the ninth). A store of a link goes through a generated
# host_set_FAMILY_MEMBER, which keeps the pointer and writes its address into the object's bytes at once, and the
# projection leaves those bytes alone: they are always what the original holds, whatever the code writes there
# after. Empty: none
ROM_OVERWRITTEN = frozenset()
# the tables of the program ROM's data that hold links (32-bit addresses of its data; symbols.txt types them: a
# u32 table with a target, or a table of an elements kind with one) and that the C reads as arrays of pointers: the
# game's loader makes each one's array from its piece of the assets (table.c's game_link_tables names them), and the
# C reads the pointer, car_handlings[model]->steering. A read of one as a number, or moved by what is no whole
# number of elements, stops the decompile. Needs LOADED_TABLES. Empty: off
ROM_LINK_TABLES = frozenset()
# (function, table): the reads of a table of ROM_LINK_TABLES that function still needs as the number the original
# holds (its result handed back through a pointer, race_car_put_frame's *p_palette): address_of(NAME[i]). Every
# other read as a number stops the decompile, and so does a pair that no read uses
ROM_LINK_NUMBERS = frozenset()
# the record kinds of the program ROM's data whose records the game's loader makes as native structs (a descriptor
# each in table.c, game_record_kinds: where each member lies in the V70's record and in the struct, and the kind
# its link leads to), their links the pointers the C keeps: car_handling->steering[wheel], not
# WHEEL_STEERING(car_handling->steering)[wheel]. Every way the C reaches a record of such a kind gives the view: a
# table of links (ROM_LINK_TABLES), a table of records, a ROM field, a typed local or parameter; the pieces keep the
# chips' bytes. A record of the kind read as bytes, a member read at another width, a pointer to one made from a
# number (rom_pointer, a data_at cast, record_at) stops the decompile: nothing is half native. Needs LOADED_TABLES.
# A 24-bit link with a byte on top (symbols.txt's top lines: OutRunners' radio_songs) is two members of its native
# record, and a list of links closed by 0 with one more record after it (elements ... closed) after a native record is
# an array of pointers closed by NULL, then the pointer to that record (closed_lists.py). A member whose target is a
# place of the state (a structure or an array of values of the work RAM: a tilemap set-up's copies of the video
# registers) is a pointer into the state, which the loader makes with ram() (ROM_MEMBER_STATE_LINK), none where the
# value is no address of the work RAM: route_map_registers->scroll_x_address[0].
# A kind with cases (symbols.txt's variant lines: records of several sizes in a stream, the road's courses) is native
# the same way, a struct with the members of all its cases and 'next' (variants.py), its loader's descriptor the
# cases; without its kind here its variant lines, and the members of its cases, say nothing. Empty: off
ROM_LINK_RECORDS = frozenset()
# "kind.member": the number's name, for a link member of a kind of ROM_LINK_RECORDS that is an array past the
# record's end and holds a number at other times (sprite_animation's frames: a frame's link when positive, else an
# order): the C reads frames[i] where it wants the pointer (NULL where the entry is no link) and frame_orders[i],
# the words in place, where it wants the number. Empty: none
# A link member of a record may be one too: the loader puts the number beside the pointer (NULL where it is no link)
ROM_LINK_MIXED = {}
# (function, name): the clears of an object's bytes the C follows by making the object's host part again from
# its bytes: after each call of the function or helper 'name' in 'function', the object at the call's first
# argument (an address: object_sync_at), and after each store of struct object's own member 'name' there (the last
# of a clear the code makes itself, start_object's slot), that object (object_sync)
ROM_FIELD_SYNCS = frozenset()
# "STRUCT.MEMBER", an object inside a structure of the state's: one that no function runs, whose ROM fields no function
# reads, and that is started again and again without a clear (OutRunners' object_area.spare_object, what start_object
# hands out when every slot is taken): its bytes may hold anything an earlier start left, which is no link of its
# handler's family. Its host part is only what the code has stored there since its bytes were last taken: the projection
# writes those links, by its handler's family, and leaves every other place as it is, and no slot is made of its bytes.
# Where a slot has no pointer nothing was stored, so no function may store NULL in another object's ROM field: the
# decompile stops at a 0. That none of the links a start stores is NULL, and that no number is stored over one before
# its bytes are next taken, is the profile's word. Empty: none
ROM_SPARES = frozenset()
# the structures that are views of some of an object family's ROM fields (a structure the code points into the
# object with, race_car_rider over race_car's driver_places): view -> {name: "object.family.member"}, the family's
# ROM field where each place of the view starts, every field in it one of the view's "view.member" entries of
# ROM_FIELDS at the same distance, with the same type. host_of(view) is the host part of the object's at that place:
# the family's members there and the view's (struct VIEW_host NAME) share it in union object_host
ROM_VIEWS = {}
# the structures and elements kinds of the program ROM's data whose links the C passes through parameters as
# typed pointers: a parameter a function walks along values of one of these elements kinds is a pointer to them
# in its signature (as one it reads a record of the program's data through is already), and a variable a caller
# gives a parameter that points at one of these kinds, every definition of which is a link of that kind (a table
# of them by name, a pointer of that kind), is that pointer too (OutRunners' test mode texts: text =
# test_mode_menu_text; test_mode_draw_texts(character, text)). Needs ROM_FIELDS. Empty: off
ROM_PARAM_KINDS = frozenset()
# "KIND.MEMBER" -> the elements kind of the values (or the structure of the records) KIND.MEMBER is an array of, a
# record of the program ROM's read in place: a pointer to such a record that the code moves on to the array is from
# there on one to its values, a variable of its own (OutRunners' upload_palette: colours = colour_block->colours;
# print_text_layer: characters = text_record->characters), not the record's moved by bytes. Empty: none
ROM_FOLLOWING = {}
# an elements kind of the program ROM's, of ROM_PARAM_KINDS -> the elements kinds of the state's whose values are as
# its: a parameter that points at the first takes a pointer to one of the others too, as C does (an object's own
# list, or text, where another call gives the program ROM's). Empty: none
ROM_KIN = {}
# the functions whose pointer result is where the next record of any kind starts, past the end of the one they read:
# const void * in the C, which the caller's record pointer takes (text_record = print_text_layer(text_record)).
# Empty: none
ROM_NEXT_RECORDS = frozenset()
# (function, kind) -> "proved" or "data": where the function moves a pointer to records (or values) of the kind, the
# program ROM's, by a count of bytes it works out that the decompiler does not see as a number times their size, but
# which is always whole records: the C moves the pointer by the records it is (places += view_offset / 4u). "proved":
# the decompiler shows it from what the function works the count out of, or stops; "data": the profile's word, for
# counts that come from another function or from the program's data. Either way the profile says that none is below 0
# (the C divides it as an unsigned number). A pair no such count is at stops it. Empty: none
ROM_BYTE_COUNTS = {}
# (function, kind) -> "proved": ROM_BYTE_COUNTS' rule for the structures of the game's state (a pointer the C keeps
# moved by a count of bytes to an array of those records inside the structure it points at:
# &screen->projected_segments[projected_offset / 16u]). Only "proved": the decompiler shows from what the function works
# the count out of that it is whole records, or stops. Empty: none
STATE_BYTE_COUNTS = {}
# (function, kind): a stack slot of the function's, every store to which is a pointer the C keeps to a record of the
# kind, the program ROM's, or to the same place of it, is that pointer (OutRunners' car_select_run: kept_setup = setup;
# set_up_background(background); kept_setup->video_register_bits), not its address. Empty: none
ROM_SLOTS = frozenset()
# (function, kind): ROM_SLOTS' rule for the structures of the game's state (time_digits_draw keeps the next digit's
# record on its stack across draw_object: saved_digit_record = digit_record + 1). Empty: none
STATE_SLOTS = frozenset()
# True: a pointer to a structure of the state's that a definition leaves pointing past its record's start, at a field
# (load_settings' settings = &game->eeprom.settings.eeprom_write_count, the bytes the crc goes over), walks its
# record: the C keeps the record's pointer, and the field's address where the code reads it (emit.walk_steps)
STATE_INTERIOR_SETS = False
# (structure, member): "proved", the evidence that every pointer to the member's records the code keeps points into
# the member of the record of 'structure' a register the whole program shares points at (the current screen's):
# arrays the code walks as rings, within their 64 KB page, back to the start by masks of the address (the screen's
# sprite places, & EFFF). The member's count a power of two. Empty: none
STATE_RINGS = {}
# True: a place of the structure pointers.BELOW says is below a structure of the state's, reached from a pointer the
# C keeps to that structure, is through UNDER_of(pointer) (object_area_of(screen)->next_list), a function ram.h has,
# made of STATE_BLOCKS (each block of the structure above has one of the structure below at BELOW's distance)
STATE_BELOW = False
# True: the address of a place of a structure of the state's that the code makes as a pointer the C keeps to it plus a
# constant, where something starts there, is the address of that place by its name (address_of(&screen->road_segments[0]),
# not address_of(screen) + 0x2000u)
STATE_KEPT_PLACES = False
# step 7 (f): True: a pointer into an array of a structure of the state's (a field that is an array of values, or
# the structures inside it by the count) that the code makes as a pointer the C keeps to the structure plus a
# constant plus a number of the array's elements it works out, is the element's address by its name and index
# (&screen->progress.checkpoints_passed[screen->player], not pointer_to(address_of(&...[0]) + screen->player))
STATE_FIELD_INDEXES = False
# step 7 (g): True: a pointer to a value of an array of the board's areas (array_kinds) that the code makes as the
# address of one of its values plus a number of values it works out is the value by the array's name and index
# (&shared->bookkeeping[bookkeeping_games_a + screen->index], not pointer_to(address_of(&...) + index * 2u))
BOARD_ARRAY_COUNTS = False
# step 7 (g): True: an access of another width than its values' at a constant address of an array of 16-bit values
# of the board's areas is the values it is made of (array_parts): a word the two halfwords, the low one first, a
# byte the low or high byte of its halfword; not mem_read32(address_of(&shared->bookkeeping[...]))
BOARD_ARRAY_PARTS = False
# step 7 (h): True: BOARD_ARRAY_COUNTS' number of values may be a register the code keeps it in, where every
# assignment of it that reaches the use is a small value whose low bits show it a whole number of the array's values
# (course_records_update's record_offset, the course times 6 bytes: &shared->bookkeeping[bookkeeping_course_records +
# record_offset / 2u])
BOARD_ARRAY_HELD_COUNTS = False
# step 7 (i): register -> (union, member, ((kind, view), ...)): a register the whole program shares, which the C
# keeps as a pointer (signatures.CONTEXT, a structure of its own), that the code also puts pointers of other kinds in
# (OutRunners' R20: the test mode's pages keep the settings in it, game->eeprom): its global is a union of a pointer
# of each (union current_views current: current.object, current.settings), the register's name a macro for the
# member of its own kind (#define current_object (current.object)), and a value the C has no pointer of the
# register's kind for, where it has one of a view's, is written through that view (current.settings =
# &game->eeprom). Empty: none
CONTEXT_VIEWS = {}
# step 7 (j): True: a copy of values of the program's data whose end the code does not read, into values of an
# array the C names (of the state's, or of the board's areas) as wide as the table's and all inside the array, is a
# memcpy into them (memcpy(&screen->lcd_text[2], lcd_speed_label, 0xEu), not copy_table(address_of(...), ...))
TYPED_TABLE_COPIES = False
# step 7 (k): the tables of the program's data (their names) that hold the low halves of the addresses of values of
# an array of the board's areas in one 64 KB page -> that array's member (OutRunners' test mode cursor cells:
# "text_layer"): the loader makes each an array of pointers to the values (game_board_link_tables, board(page |
# value)), and the C reads the pointer where the original puts the page's high half to the link
# (test_mode_menu_cursor_cells[cursor], not ARRAY_LINK(video->text_layer, ...)); a read of one as a number stops
# the decompile. Empty: none
BOARD_LINK_TABLES = {}
# step 7, blocks (sixth round): "STRUCT.member" of a structure of the state's whose records are an array inside one
# structure with a host part (a block of STATE_BLOCKS at the start of a 64 KB page each), and whose member is an array
# of 16-bit links to objects of that block (symbols.txt's u16[N] object: the low halves the original keeps): the C keeps
# a struct object * for each in the record's host part, held in its holder's (low_link_arrays.py: the object area's two
# lists, run_objects' current_object = list_entry[0]); the projection writes each object's offset in its holder and
# takes back the object that starts there. The functions reach them through the host part (a walk from the first,
# a store by an index), and a clear of a record's halfwords or blocks is a memset with the record's sync after it;
# anything else stops the decompile. Empty: none
STATE_LOW_LINK_ARRAYS = frozenset()
# step 7, blocks (sixth round): structures of STATE_BLOCKS' with a block each of more than one (the screens) whose
# blocks the code tells apart by bits of a pointer's address (init_screen's index = address_of(screen) >> 16; and
# & 1u): the C says which block the pointer is, with the number the original's address gives each (which_blocks.py:
# index = screen == &game->screen_1 ? 0u : 1u;). Empty: none
STATE_WHICH_BLOCKS = frozenset()
# step 7, ring (sixth round): {function: (register, bytes)}: in the function the register holds, all along, the start
# of a record of 'bytes' bytes that lies inside one 64 KB page (OutRunners' race_car_draw: R20, current_object, an
# object of 0x100 bytes at a multiple of 0x100). A copy of the low half of one pointer into that record over the low
# half of another ("xch.h", "mov.h"), each proved by the definitions that reach it to hold an address inside the
# record, is a copy of the whole pointer: second_rider = first_rider, not pointer_to(LINKED(...))
# (decompiler/page_locals.py). A function named where nothing is rewritten stops the decompile. Empty: none
PAGE_LOCAL_POINTERS = {}
# step 9: (function, register): the function writes the low half of a pointer over the register, whose high half is
# what the handler that ran before left there, and reads the whole as that pointer (OutRunners' race_cars_start: R12, the
# car the riders' gestures follow). The line says the high half left there is always the pointer's own page, what the
# scenarios show and no analysis proves; the C copies the whole pointer. One that writes none stops it. Empty: none
PAGE_KEPT_WRITES = frozenset()
# step 7, ring (sixth round): the functions in which a pointer into an array of values of the board's areas
# (BOARD_MOVED_POINTERS) moved back by a variable that every assignment reaching there makes a multiple of a value's
# bytes is the pointer less the variable's quotient (road_surface_lines: scroll_place - line_count / 2u, not
# pointer_to(address_of(scroll_place) - line_count)). A function named where no such move is written stops the
# decompile. Empty: none
BOARD_SCALED_MOVES = frozenset()
# step 7, cells (sixth round): a function -> the names of tables of the program's data that lie back to back, which it
# walks with one register from the first one's start (OutRunners' input test: the controls' number cells, the
# switches' records closed by FF FF, then the SERVICE and TEST cells, one register over all three): the core follows
# the register's value through the function (walk_splits.py: a loop of a known count, a loop to a closing the data
# holds) and starts each next table's part where the walk reaches its start, so that the C has a variable for each
# table, typed by its kind; a walk it cannot follow, or that crosses into a table elsewhere than at its start, stops
# the decompile. Empty: none
TABLE_WALK_SPLITS = {}
# step 7, cells (sixth round, item 4): True: a read of a register of CONTEXT_VIEWS where every definition that
# reaches it is one of the function's own that writes it through one view (current.settings = &game->eeprom) goes
# through that view, as the kind of the view (&current.settings->settings.time_difficulty[0]). Off: through the
# register's own kind (pointer_to(address_of(&current_object->y)))
CONTEXT_VIEW_READS = False
# step 9: True: a pointer to a value of an array of values of the state's (symbols.txt: var NAME[COUNT] TYPE, or a
# structure's array) where the original adds a number of its values the code works out to the address of one of them
# is that value of the array (&game->analog_raw[screen_turn * 4u], not pointer_to(analog_raw_ADDRESS + screen_turn *
# 4u)). Off: the address
STATE_ARRAY_COUNTS = False
# step 7, ring: True: a field of a record of a ring of the state's (STATE_RINGS) that the code reads or writes at the
# ring's start plus a number of bytes it works out, a whole number of records (STATE_FIELD_INDEXES' element_index),
# is the record by its index and the field by its name (screen->road_segments[(segment_offset & 0x7FFu) * 2u /
# 0x20u].half_width, not ROAD_SEGMENT(address_of(&screen->road_segments[0]) + (segment_offset & 0x7FFu) * 2u)->...)
STATE_RING_RECORDS = False
# step 7, ring: "STRUCT.FIELD" -> (member, functions): a 16-bit field of the state's that holds a byte offset of a
# record of the ring 'member' of STATE_RINGS from the ring's start (the car's segment_offset). Every store of it the
# code makes is proved a whole number of the ring's records inside it (from constants, masks and low bits, the
# field's own value, the ring's records), but in 'functions', whose stores the profile's evidence takes (a bound of
# the data); a pointer the code makes as the ring's start plus one, added or in its 64 KB page (PAGE_ADD), is the
# record by its index (&screen->road_segments[player_car->segment_offset / 0x20u]), and a mask of a stored offset
# keeps only the bits its values can have (& 0xAFFFu after + 0x20u: & 0xFFFu, the ring's wrap). Empty: none
STATE_RING_OFFSETS = {}
# step 7, ring (second round): True: a pointer the C keeps to a record of a ring of STATE_RING_OFFSETS' is proved
# inside the ring (no record past its last) through what it is copied from, the ring's own wrap of a record of it
# ((p + 0x20) & ~0x5000, at every record of the ring and the one before its first), the ring's start plus a byte
# offset masked within the ring, and a parameter the C types as a record of the ring that every call of the function
# passes so proved; such a pointer moved and wrapped is the record by its number (&screen->road_segments[(next -
# screen->road_segments + 1) & 0x7Fu]). False: a field's read and a handback only
STATE_RING_WALKS = False
# step 7, ring (second round): function -> bytes: in the function, a pointer the C keeps to a record of a ring of
# STATE_RING_OFFSETS' moved by a register that holds a whole number of records, never more than 'bytes' either way
# (the profile's evidence: a bound of the data), whose moved value only the register's next operations read until
# the ring's own bits bring it back to a record of the ring (+ shift_offset, then | 0x2000 and & 0xAFFF on the low
# half), is the record by its number where it is moved (&screen->road_segments[(segment_record -
# screen->road_segments + shift_offset / 0x20u) & 0x7Fu]) and those operations the pointer itself. Empty: none
STATE_RING_SHIFTS = {}
# step 7, ring (second round): True: a pointer the C keeps to the first record of a ring of STATE_RING_OFFSETS' (the
# ring's start on every way there) moved in its 64 KB page by a register the function stores into a field of
# STATE_RING_OFFSETS' whose stores there the profile's evidence takes is the record by that offset
# (&screen->road_segments[grid_segment / 0x20u], not pointer_to(LINKED(address_of(start_record), ...))). False: none
STATE_RING_EVIDENCE_PLACES = False
# step 7, ring (third round): True: the address of a record of an array of the state masked within a page the array
# starts at in every block of its owner (and that shifted right by the record's size's bits) is the record's number
# in the array ((view_record - screen->projected_segments) * 0x10u & 0xFFFu, not address_of(view_record) & 0xFFFu),
# where every definition of the pointer is the owner's shared pointer plus the array's start and whole records, or
# the pointer moved by whole records; only as a register's whole value or a term of a sum that is. False: none
STATE_RECORD_NUMBERS = False
# step 7, ring (third round): True: two pointers the C keeps to records of one structure of the state compared for
# equality are compared as pointers (ahead_race != race, not address_of(ahead_race) != address_of(race)). False: none
STATE_POINTER_COMPARES = False
# step 7, ring (fourth round): True: STATE_FIELD_INDEXES' element also where the pointer the code adds to is no pointer
# the C keeps but a link to an object of a known family that a field of the state holds (RAM_FIELDS, its target
# object.FAMILY in symbols.txt): &host_of(current_object)->road_tiles_change.road->road_surface.page_table[table_half],
# not pointer_to(address_of(host_of(current_object)->road_tiles_change.road) + 0x18u + table_half). False: none
STATE_LINKED_FIELD_INDEXES = False
# step 7, ring (fourth round): True: a 32-bit temporary an addressing mode makes (a double indirect: player_car_update's
# "inc.b 60[24[R25]]") whose value reads only fields of the state's structures, and whose C name the function's C
# reads nowhere (the accesses through it are written by the field's name), is not written: its assignment is the
# only line that names it. False: written
STATE_UNREAD_TEMPS = False
# step 7, ring (fourth round, group 1): True: a field of a view of ROM_VIEWS may be a link into the state (RAM_FIELDS)
# where the family's field at the same distance of every place of the view is one too, of the same kind: the view's
# host part is the family's there, so it holds the same host pointer (race_car_spray's effect over race_car's
# spray_2_effect and spray_1_effect). False: a view holds links into the program's data only
STATE_VIEW_LINKS = False
# step 7, ring (fifth round, item 3): True: a place of a view of ROM_VIEWS may be an array of the view's records nested
# in an object family's scoped fields (symbols.txt's "scoped object race_car 90 riders race_car_rider[2]", the
# place "riders": "object.race_car.riders"): the view's fields of each record are the family's ROM fields there
# (riders[0].seat_places), the family's host part holds an array of the view's host parts there (struct
# race_car_rider_host riders[2], a slot for each 4 bytes of a record), and host_of(record) is the host part of its
# number. False: a place is a ROM field of the family's where the view starts
NESTED_ROM_VIEWS = False
# step 7, ring (fifth round, item 4): True: an entry of ROM_MIXED may be an object family's field of STATE_LOW_LINKS
# (OutRunners' player_car.hit_other: the low half of the hit object's address after a hit of kind 1, the other car's
# player after one of kind 2): the number is a name of its own beside the field's in a union of the family's
# (hit_player); a store of a pointer is the host part's pointer, of anything else the number and NULL; a read into a
# page the pointer, any other read the number. The projection writes the low half only when there is a pointer, and
# takes the bytes back as a link only when they are the low half of an object's start in the object's page (no
# object starts in the first bytes of its page: a number less than the first object's offset is no link). False: such
# an entry stops the decompile
STATE_LOW_MIXED = False
# step 7, ring (fourth round, group 1): True: a pointer to an array of values (an "elements" kind) where the original
# holds the address of a field as wide inside a structure nested in the one a pointer the C keeps points at is the
# field's address by its path (&record->state.wheel_effect_2), as one of the structure's own fields is. False: only its
# own fields (pointer_to(address_of(&record->state.wheel_effect_2)) for the nested one)
STATE_NESTED_ELEMENTS = False
# step 7, ring (fifth round): True: a field of an object family's in RAM_FIELDS may be a link into an array of the
# board's areas (its kind an "elements" kind of an array of BOARD_BLOCKS, with BOARD_POINTERS), as a struct's field may
# (board_fields): the object's host part keeps the pointer (host_of(object)->road_surface.line_scroll_table), the
# projection writes its address into the object's bytes and reads it back with board_array_link. Off: RAM_FIELDS
# refuses such a field ("points at no structure of the state")
OBJECT_BOARD_FIELDS = False
# step 7, ring (fifth round): True: a 32-bit member of BOARD_LINK_MEMBERS holds the whole address of a value of its
# array, not the low half in a page (OutRunners' road_surface_layer_setup.line_scroll_table: 31C1C0): the loader puts
# the pointer there (ROM_MEMBER_BOARD of 4 bytes; NULL for 0), and the C reads it as the pointer. Off: 16-bit ones only
BOARD_LINK_ADDRESSES = False
# step 7, ring (fifth round): True: a pointer the C keeps into an array of halfwords of the board's areas moved by a
# constant number of bytes and counts of bytes, each a whole number of its values, is the pointer moved by values: a
# fill of halfwords from one (set_halfwords) is fill_halfwords(pointer + values, ...) (OutRunners' road_surface_start:
# the line select tables of the four pages, line_select_table - 224 ...), a place the code works out from one is the
# pointer plus the values (car_select_skew_floor: rowscroll_address + 104 + ((near_page & 0xCu) << 7) * 2). Off:
# set_halfwords(address_of(pointer) + bytes, ...), pointer_to(address_of(pointer) + bytes)
BOARD_MOVED_POINTERS = False
# step 7, ring (fifth round, item 2): True: with BOARD_ARRAY_PARTS, a store of a byte at a constant address of an array
# of 16-bit values of the board's areas writes that byte of its halfword and keeps the other (OutRunners'
# vblank_update_scrolls: video->registers[video_line_control] = (video->registers[video_line_control] & 0xFFu) |
# (control_byte << 8u), the line control register's high byte). Off: such a store stops the decompile
BOARD_BYTE_STORES = False
# step 7, ring (fifth round, item 2): True: an access at a value of an array of BOARD_BLOCKS (not of HALF_AREAS) plus a
# number of its values the code works out is that value of the array, by the number of the first and the count
# (video->registers[nbg0_scroll_x + running_layer * 2u]); a wider store there, of the board's, its values from it on
# (element_run: a layer's 16.16 scroll into two halfword registers). Off: by the address (mem_write32(address_of(
# &video->registers[nbg0_scroll_x]) + running_layer * 4u, ...))
BOARD_INDEXED_VALUES = False
# step 7, ring (fifth round, item 2): True: a forward copy of halfwords or bytes between values of an array of
# BOARD_BLOCKS at a constant address and values of one array of the state's or the program's data (typed_slice: no
# memory of the board's, so the two never overlap) is memcpy of the two slices (int_vector_40: memcpy(
# &video->registers[nbg2_scroll_x], &game->video_registers[0x10], 0x10u), the scrolls the vertical blank sends). Off:
# move_halfwords(address_of(&video->registers[nbg2_scroll_x]), ...)
BOARD_SLICE_MOVES = False
# the arrays of BOARD_BLOCKS an access BOARD_INDEXED_VALUES writes reached (Memory.access fills it)
indexed_values_used = set()
# step 7, cells: elements kinds of 16-bit values every table of which is one of BOARD_LINK_TABLES, which the code walks
# with a pointer (OutRunners' test_mode_cells: the bars' cells): a pointer of the kind points into the loader's array
# of pointers (uint16_t *const *bar_cells), and a value read through it is the pointer to the board's value, where the
# original puts the page's high half to it (cell = bar_cells[0], or range_cell_a = bar_cells[0] then cell =
# range_cell_a; not ARRAY_LINK(video->text_layer, ...)); a value read through it as a number stops the decompile.
# Empty: none
BOARD_LINK_WALKS = frozenset()
# step 7, cells (second round): "KIND.MEMBER" of a kind of ROM_LINK_RECORDS, a 16-bit member that holds the low half
# of the address of a value of an array of the board's areas in one 64 KB page, or 0 for none (OutRunners'
# output_test_output.cell: a 0 ends the output test's list) -> that array's member ("text_layer"): the loader puts the
# pointer to the value there (board(page | value), ROM_MEMBER_BOARD; NULL for 0), the C reads it where the original
# puts the page's high half to it (cell = output->cell, not ARRAY_LINK(video->text_layer, output->cell)) and tests it
# for NULL where the original tests the number for 0; any other read of it as a number stops the decompile.
# Empty: none
BOARD_LINK_MEMBERS = {}
# step 7, cells (second round): "KIND.MEMBER" of a kind of ROM_LINK_RECORDS, an unsigned 32-bit member that holds a
# number of bytes the code moves a pointer into an array of the board's areas by (OutRunners' time_digit_step.cell_step:
# the cells to a time's next digit, 2 bytes each) -> that array's member ("text_layer"): the loader puts the number of
# values there (ROM_MEMBER_BOARD_STEP; the assets do not load where one is no whole number of values), and the C moves
# the pointer by it (cell += digit_step->cell_step, not cell = pointer_to(address_of(cell) + digit_step->cell_step));
# any other read of it as a number stops the decompile. Empty: none
BOARD_STEP_MEMBERS = {}
# step 7, cells (third round): True: a place of a device the C keeps (DEVICE_PLACES) with its low byte replaced, where
# every place it may be is in one device and one 256-byte page of it (this function's code says so: constants, the
# same with their low byte replaced), is the device's place at that page and the new byte (OutRunners' input test:
# port_a = DEVICE_PLACE(IO_CHIP_1, item[0]), not IN_PAGE(port_a, item[0])): the same number. One the option takes
# nowhere stops the decompile. Off: IN_PAGE(place, low)
DEVICE_PAGE_PLACES = False
# step 7, cells (third round): kinds of ROM_LINK_RECORDS whose records end with values closed by 0, their last field an
# array with no count (OutRunners' text_layer_record: a cell, an attribute, the characters and their 0), one record
# after another in the program's data: the loader lays the native records out one after another as the data has them,
# the struct packed and the values with their 0 right after it (table.c: the kind's 'closed', the values' width), so
# that the place past a record's 0 the code walks to is the next record, as in the original (print_text_layer's
# handback, which print_text_layer_list goes on with). A stream ends at a record of a member's closing value
# (BOARD_LINK_CLOSINGS: a list's FFFF), a partial record of that member, or where no whole record follows. Its values
# may be a ROM_FOLLOWING entry's, as they follow the native struct too (text_record->characters). One that is
# no such kind stops the decompile. Empty: none
CLOSED_RECORDS = frozenset()
# step 7, cells (third round): "KIND.MEMBER" of BOARD_LINK_MEMBERS -> the value of it that stands for no value, NULL,
# instead of 0 (OutRunners' text_layer_record.cell: FFFF closes a list of texts): the loader puts NULL for it and the
# pointer for any other value, 0 too, and refuses a value outside the array; the C tests the member for NULL where the
# original tests the number for that value (text_record->cell != NULL), and an OR the code puts to the member with a
# constant every value of the array has the bits of (the network check's 0xF000u | text_record->cell) is the member
# itself; any other test of it stops the decompile. Empty: none (0 is none, and no value is checked)
BOARD_LINK_CLOSINGS = {}
# step 7, cells (fifth round): a kind of CLOSED_RECORDS -> the name of a member the loader makes in each of its native
# records: a pointer to the record that follows it in its stream, the one past its values' 0 (NULL past the stream's
# last). Its first member, a link of BOARD_LINK_MEMBERS, holding none (0, or its closing value) ends a stream: a record
# of that member alone (OutRunners' test_mode_text_line: a test mode text's lines, each a cell and its characters closed
# by 0, the text closed by a cell of 0). Only with CLOSED_RECORD_WALKS, which reads it. Empty: none
CLOSED_RECORD_NEXTS = {}
# step 7, cells (fifth round): a function -> a kind of CLOSED_RECORD_NEXTS whose records it walks with one register:
# the register points at a record, reads its first members, moves on to its values (the ROM_FOLLOWING member), reads
# them one by one to the closing 0 and goes back to where it reads the next record (test_mode_draw_texts). The core
# proves that the walk is closed there (closed_nexts.py: the values are only read at the register and stepped by one
# value each, and the only way back to the record is the test of the value just read for 0), so that the register is
# then at the record that follows: the C keeps the record in the register's variable, walks the values with a
# variable of their own (a free register of the function's, which symbols.txt names) and goes on with record->NEXT.
# Anything else stops the decompile. Empty: none
CLOSED_RECORD_WALKS = {}
# step 7, views: the arrays of records of STATE_BLOCKS (their members) a variable reaches by a record's number as
# block_numbers.py reaches BOARD_BLOCKS': the number shifted by the record's size kept in a variable of its own,
# or that plus a constant (a base the places add the rest of the array's address to: a screen's lamps,
# GAME_VARIABLES + 4 * index, its checkpoint lamp at C0 of it and its leader lamp at C8):
# game->checkpoint_lamps[seat].timer, not pointer_to(GAME_VARIABLES + screen->index * 4u)->checkpoint_timer. One
# that no place reaches stops the decompile. Empty: none
STATE_BLOCK_NUMBERS = frozenset()
# step 9: the arrays of records of STATE_BLOCKS (their members) the code reaches by a number multiplied by the record's
# size, whatever the size (no power of two: 6 bytes), kept in bytes in a variable it uses for other things too, or
# worked out in the address: game->course_records[record_offset / 6u].time, &game->course_records[...].name[0]. The
# claim: the number is one of the array's, so that a cut of the product to 8 or 16 bits cuts nothing. One that no
# place reaches stops the decompile. Empty: none
STATE_COUNTED_RECORDS = frozenset()
# step 7, views: True: a field of a structure of the state's reached through a number the code made from a pointer
# the C keeps to it plus a constant, the pointer unchanged on the way (made_places.py), is the field through that
# pointer (screen->accepted_players[player], not SCREEN(entry_place - 0x300u)->...). False: a view over the number
STATE_MADE_PLACES = False
# step 7, views (round 2): True: a register the code holds a number in (pointers.py notes no place of it) that it
# then sets, from that number and a pointer the program keeps in a register, to a place of the state's (a
# structure or an array of values of the work RAM's, where pointers.py notes it after: screen + 3800 + 8 * the
# points buffer's half; not an address of the number alone, test_mode_output_test_draw's) starts a variable of its own
# there, as STATE_SHIFTED_NUMBERS' records do (made_places.number_place): the number one variable, the place
# another, which can be a pointer (uint16_t *points); and one at a field of a structure of the state's that the code
# moves on to the values of an array of the state's after it (screen + F84, the stretches' count, then their ends:
# stretch_ends), the values a variable of their own. Not a context register's (a global of the C). None at all
# stops the decompile. False: one variable
STATE_NUMBER_PLACES = False
# step 7, views (round 2): True: a copy or fill of a part of a record of the state's reached through a link field
# the C keeps as a pointer in a host part (RAM_FIELDS: screen's race) is the part through that pointer
# (memset(&host_of(screen)->race->state, 0, sizeof host_of(screen)->race->state)), not a view over the link's number
# (RACE(address_of(host_of(screen)->race))->state) (made_places.loaded_pointer). None at all stops the decompile.
# False: the view
STATE_LINKED_COPIES = False
# step 7, views (round 3): True: a copy of values of the program's data whose end the code does not read over the
# whole of a structure of the state's (or a member of one) made only of values as wide as the table's, one after the
# other with nothing between them or inside them and no host part (init_mixer: mixer_register_defaults' halfwords
# over mixer_values, a mixer_register_set), is a memcpy of the structure (memcpy(&screen->mixer_values,
# mixer_register_defaults, sizeof screen->mixer_values)): the values keep their order and width on any processor, as
# copy_table's do (rom_copies.record_copy). None at all stops the decompile. False: copy_table
TYPED_RECORD_COPIES = False
# step 7, views (round 4): functions where, in a block, a register set to a pointer the program keeps in a context
# register plus a constant, read only as the whole address of memory, is then moved on by a constant (OutRunners'
# step_screen_fade: screen + 19F, a byte of colour_offset_select, "mov.b #C0, [R19+]", then 1A0, the colour
# offsets): the reads are of the pointer plus the constant, and the moved register the pointer plus the moved
# constant, so that its first value is no variable and the moved one a place of the state's
# (mixer_register = &screen->mixer_values.colour_offsets[0]; expressions.fold_step_places). A function named here
# where nothing is folded stops the decompile. Empty: none
FOLDED_STEP_PLACES = frozenset()
# step 7, views (round 4): True: a place inside an object a local pointer holds, where pointers.py notes the
# pointer is a link of a family at the object's start (symbols.txt's object.FAMILY: name_entry_lcd's name_entry),
# is the place in that family's view, as the function's own object's (STATE_FIELD_INDEXES):
# name_place = &object->name_entry.name.letters[0], not pointer_to(address_of(object) + 0xA0u). None at all stops
# the decompile. False: the function's own family only
LINKED_FAMILY_PLACES = False
# step 7, views (round 4): True: a forward copy of bytes or halfwords whose two ends are values of one array each,
# of two different structures of the state's neither of which holds the other (screen's lcd_text, an object's
# time text: no byte of one is a byte of the other), is memcpy of the two slices, the bytes in the same order
# (name_entry_lcd_update: memcpy(&screen->lcd_text[3], &...->name_entry.time.characters[0], 0x7u)); an object's place
# through a link of a family (a ROM field's) is in that family's view. None at all stops the decompile. False:
# move_bytes
TYPED_SLICE_MOVES = False
# step 7, views (round 4): True: a copy into a device's places (COPIES_INTO_DEVICES) from members of a structure
# one after the other, each a value or values of an array of the copy's width, is one copy_values_at for each
# member, in order (vblank_update_mixer: colour_offset_select, then colour_offsets: the bus writes the same values
# at the same places in the same order). None at all stops the decompile. False: move_halfwords_at
MEMBER_DEVICE_COPIES = False
# step 7, views (group 1): members of struct object that are no family's own (every family has them: parent), into
# which the code stores a link into the state, with the sync of the slot of a family that keeps a link there after
# it (an object whose family it does not know: the background's objects, started from the data). The C keeps the
# pointer and stores it through a generated host_set_MEMBER(object, pointer), which writes its address into the
# bytes and makes that slot of the object's live family again from them (object_sync_field), as host_set_list_data
# does a link of the program's data. A member no such store goes into stops the decompile. Empty: the address
# into the bytes, then object_sync_field
STATE_OBJECT_SETTERS = frozenset()
# step 7, views (group 3): a record of the program ROM's of ROM_PARAM_KINDS -> the structures of the state's with
# its first members (the same widths and signs at the same offsets, its array of values an array of the same
# values): a variable every definition of which leaves it at the start of one of them, and which a call hands to a
# parameter that takes the record, is a pointer to that structure, and the call takes it with a cast to the
# record's (C cannot nest a structure with a flexible array in another: an object holds a time_text, draw_text
# takes a sprite_text_record: draw_text((const struct sprite_text_record *)text)). noise_report counts the cast
# with the pointer conversions. A structure no variable is typed by stops the decompile. Empty: the address the
# original holds, draw_text(pointer_to(text))
ROM_STRUCT_KIN = {}
# step 7, views (fifth round, group 1): arrays of an object family's links to objects, kept as pointers in its host
# part, a slot each, as RAM_FIELDS keeps one (decompiler/link_arrays.py): "object.FAMILY.member": (slots, the
# member that counts the slots that hold links or None, None or (the ROM_OVERWRITTEN field of the slot past the
# array's own, (the handlers in which that slot is the array's))). The C reaches them by an index or a pointer
# that walks them (struct object **fade_slot). Empty: none
STATE_LINK_ARRAYS = {}
# step 7, views (fifth round, group 1): members of struct object no family owns that hold a link into the state
# (previous_place), kept in a slot of union object_host common to every family (decompiler/object_host_slots.py):
# read there, stored through STATE_OBJECT_SETTERS' host_set_MEMBER (the bytes at once), any other store into their
# bytes followed by object_sync_field. Empty: none
STATE_OBJECT_SLOTS = frozenset()
# step 7, views (sixth round): the walks over the sprite places of the frame before that the original keeps as an
# address into the screen's ring of places or into the program's table of blank places (decompiler/row_places.py):
# "local": (the base's name, (the functions), "struct.ring", the ring's halfwords' field, the table, the object's
# member of STATE_OBJECT_SLOTS that keeps the first place). The C keeps the base (the table, or the ring's halfwords)
# and the index of a halfword in it, stepped and wrapped in halfwords, read as &base[index]. Empty: the address
ROW_PLACES = {}
# step 7, blocks: True: a fill with 0 out of the ROM's block of zeros (ZERO_BLOCK) of whole values of one array the C
# names, one after the other (of the state's, or a member of a structure a register points at), is a memset of
# them (memset(&screen->road_segments[0], 0, 0x400u)); and one of a whole record with a host part, which the C
# makes again from its bytes after it (ROM_FIELD_SYNCS), is a memset with that sync after it (memset(player_car, 0,
# sizeof *player_car); car_sync(player_car);). Values with a host part, or a fill the program syncs after, are
# none: the helper puts the host parts into the work RAM around the fill and takes them back. Empty: none
TYPED_ZERO_SLICES = False
# step 7, blocks: True: a copy of values of the program's data whose end the code does not read, into values of an
# array of the family of the object a pointer the C keeps points at (a scoped field that is an array), as wide as the
# table's and all inside it, is a memcpy into them (memcpy(&current_object->road_surface.page_table[0],
# road_surface_page_words, 0x3Cu)), as TYPED_TABLE_COPIES' into the arrays of the state. Empty: none
TYPED_ARRAY_COPIES = False
# step 7, blocks: True: a forward move of bytes (a copy or a fill) along an array of bytes of the state's that a pointer
# the C keeps points into, whose ends the code reads, is memmove or memset through the pointer, each end it reads a
# pointer of that kind too, the pointer on by the count (string_ends.py: lcd_update's memmove(text_place, text_place +
# 1, scroll_width); text_end = text_place + scroll_width;). Empty: none
STRING_END_POINTERS = False
# step 7, blocks: True: a copy of a constant count of halfwords from a pointer the C keeps (or a table of the program's
# data by its name) into values of an array of the board's areas a pointer the C keeps points at is the loop of its
# values, one at a time from the first up as the original copies them, whatever the two overlap (bookkeeping_copy:
# for (uint32_t repeat = 0; repeat < 0x3Eu; repeat++) destination[repeat] = source[repeat];). Empty: none
KEPT_POINTER_COPIES = False
# step 7, blocks (third round): True: a fill with 0 over a constant range of the work RAM that holds variables HOST
# keeps is the assignments of its variables, each by its own name (host_clears.py: network_check's
# game->machine_count = 0u; world->player_count = 0u; ...), and no write to the bytes no variable names, which nothing
# the decompiler sees reaches. Off: the helper's line over the state's bytes
HOST_CLEARS = False
# step 7, blocks (third round): True: values of an array of the game's state at a constant address, one after the
# other, are the place of the first by the array's name where typed_slice() asks for them (state_slices.py:
# init_video's memcpy(&game->video_registers[1], video_register_defaults, 0x8Eu)). Off: none
STATE_ARRAY_SLICES = False
# step 7, blocks (third round): True: a fill with 0 over members of a structure of the state's that a pointer the C
# keeps points at or is above is the assignments of its members, each by its own name, and no write to the bytes no
# name of the structure holds (host_clears.members: clear_objects' memset of the slots and the spare object's first
# four fields). Off: the helper's line
MEMBER_CLEARS = False
# step 7, blocks (fourth round): the functions whose loops that clear memory block after block, each right after the one
# before, are one clear of what they cover: memset of the C's places that cover those bytes, whole (loop_clears.py:
# clear_video_ram's memset(video, 0, offsetof(struct video_ram, video_control)), the boot's memset(game->stacks, 0,
# sizeof game->stacks)), bracketed by HOST_ram_begin and HOST_ram_end where they hold the host's. Empty: none, the loops
LOOP_CLEARS = frozenset()
# step 7, blocks (fourth round): the functions whose loop copies the values of a walk of the state's records to their
# own places in another, one after the other, is one memcpy of the records on each way into it (record_copies.py:
# link_receive_records' memcpy(game->race_copies, game->isdn_races, sizeof game->isdn_races)). Empty: none, the loop
STATE_RECORD_COPIES = frozenset()
# step 7, blocks (fourth round): function -> (structure, bytes): the functions whose loop fills a record of the
# structure a pointer the C keeps points at from bytes one after the other, a byte into the field that holds it in the
# V70's order, as STRUCT_from_bytes, the reader of the record's first bytes projection.c makes from the structure's
# layout (link_copy_records_in's race_from_bytes(race_records, board_records)). Empty: none, the bytes field by field
STATE_RECORD_BYTES = {}
# step 7, blocks (fifth round): the tables of the program's data (their names) that hold the 32-bit addresses of places
# of the state, a record of a block of STATE_BLOCKS or a value of the work RAM (symbols.txt types the links: a structure
# or an elements kind of the work RAM's; the table has a count): the loader makes each an array of pointers into the
# state (game_link_tables, ROM_RECORD_STATE: ram()), and the C reads the pointer (seat_credits_addresses[index], not
# pointer_to(seat_credits_addresses[index])); a read of one as a number, or a table none of whose pointers is read,
# stops the decompile. Needs LOADED_TABLES. Empty: none
STATE_LINK_TABLES = frozenset()
# step 7, blocks (fifth round): the functions in which a test of a place of the state's nested in a test of the same
# place the other way, with nothing between that writes it or calls, goes with its body: the code after two ways
# written once for each, the test there deciding which way came (check_game_start's credit taken only without free
# play; symbols.txt's "unread" line says the register that body read is none of the function's). Empty: none
REPEATED_TESTS = frozenset()
# step 7, blocks (fifth round, group 5): the tables of the program's data that are a task's first interrupt frame (R0-R28,
# its PC and its PSW, which the original copies into a stack for the VBLANK's task swap to return into) -> the name of
# the C function that starts the task as the frame says (decompiler/task_starts.py): the copy is task_start(NAME), the
# runtime's, not copy_table(WORK_RAM + 0x1FF84u, second_task_start_frame, 0x1Fu); table.c's NAME sets the registers the
# whole program shares as the frame has them and calls the function at its PC. Empty: none
TASK_START_FRAMES = {}
# step 7, blocks (fifth round, group 5): True: the wait for a frame polls a byte of the state the C names, and the
# runtime's frame_wait takes its place (frame_wait(&game->frame_ready), not frame_wait(frame_ready_ADDRESS)); a poll of
# anything else, or none, stops the decompile. False: the address
FRAME_WAIT_PLACES = False
# step 7, context: True: a function that only takes a scratch context register from its caller into the functions it
# calls (never reads nor writes it itself, hands none of it back) is no global user of it by that alone
# (decompile.global_users): the register is its parameter like any other register's, and a caller it is the global
# variable of only for that is none either (update_coins' r12 = SCREEN_1 for insert_coin, which hands it to
# show_title_on_credit). A function that calls a global user, or that is one, still is. Off: every such function
# is one
SCRATCH_THROUGH_PARAMS = False
# step 7, context: True: the part a partial write of a register keeps, where it is a constant on every way to it (known
# bit by bit, ones and zeros: kept_bits.py), is that constant: the test mode's cells written as their colour and their
# character (0x6600u | now_testing[0]), not (character & ~0xFFu) | now_testing[0]. Off: only a kept part known zero
# is folded (knownbits.py)
KEPT_CONSTANT_BITS = False
# step 7, context (second round): True: divux by a constant divisor leaves a remainder below it, so the bits of the
# remainder's register above the divisor's are known zero (knownbits.py): the test mode's digits, a remainder of a
# division by 10 plus the zero character, are a halfword (uint16_t)(digit + zero_character), not a partial write of
# the remainder's register, and the colours the draws hand back are then known within their halfword. Off: nothing
# is known of a division's results
DIVISION_REMAINDERS = False
# step 7, context (second round): True: in a function where a scratch context register is the global variable
# (signatures.GLOBAL_USERS), a web of it whose reads in the function's own expressions only the function's own writes
# reach (no value it held at the start, none a call or an interrupt leaves) is a local of its own, in a register the
# function does not use, and the global variable gets its value right after each write (scratch_webs.py): what a call,
# an effect or the function's end reads is as before, the function's own reads take the local
# (draw_object_between_segments' next projected segment: next_segment->scale, not PROJECTED_SEGMENT(r12)->scale).
# Off: such a web is the global variable where it reaches a call or the function's end
SCRATCH_OWN_WEBS = False
# step 7, context (third round): True (with SCRATCH_OWN_WEBS): a link read into the register by a register the block then
# moves on by 4 is a list's walk, which the moves leave alone, only where the block's branch tests what it read (the
# convoy's closed list); a walk of slots nothing tests is moved as any web (road_tiles_change_update's pages:
# page = source_slot[0]; move_string(page, ...)). Off: every such read is a list's walk
SCRATCH_UNTESTED_WALKS = False
# step 7, context (third round): True: a copy of whole values (MOVCU, the same count both ways) into a device's places
# (device_places.py) whose source is values of one array the C names (typed_slice: the state's, or a member of a
# structure a register points at) is copy_values_at(place, &array[i], count): the values as the C has them, each
# written at its place as the bus writes it (the mixer's registers from the screen's mixer_values.registers), not
# move_halfwords_at(place, address_of(&...), count). Off: such a copy reads its source by the address
COPIES_INTO_DEVICES = False
# step 7, context (fourth round): {(function, register)}: the webs of the register in the function that hold two
# halfwords, written a half at a time, whose every read is its low half, its high half, a store of it with one long or
# what a call or the way out reads, as two variables (decompiler/register_halves.py): the song title's
# slide = slide - speed and its y, not position = (position & ~0xFFFFu) | (uint16_t)(position - speed). Each must be
# split. Empty: such a register is one variable
REGISTER_HALVES = frozenset()
# step 7, context (fourth round): {function}: in the function, a long loaded into a register from a place a register
# points at, then in the same block the register's low half written from what it read of the low half, nothing between
# reading the register or writing memory, as one write that reads the two halfwords (player_car_check_rivals'
# position: (segment << 16) | (uint16_t)(segment_fraction << 9), not (position & ~0xFFFFu) | ...). Each must have
# one. Empty: the long, then the write of its low half
LOAD_HALF_MERGES = frozenset()
# step 7, context (fifth round): {function: (register, ...)}: the calls through a memory slot in these functions
# (test_mode_frame's test_mode_routine) run code whose end leaves nothing of these scratch context registers
# (signatures.SCRATCH_CONTEXT) that anything reads: what runs after such code is what the slot's caller does after the
# call, and nothing of them is live there (dataflow.Program.quiet), so the code the slot holds is no global user of them
# for its end, and the call reads of them only what that code reads where it starts (decompile.quiet_ends). Each must
# call through a slot whose functions no other slot holds, and nothing of its registers may be live after its calls
# (decompile.check_quiet_ends). Empty: the end of every function a slot holds leaves them to whatever runs next (the
# object handlers' race_cars_start reads R12's high half)
SCRATCH_SLOT_ENDS = {}
# step 7, context (fifth round): {register}: an interrupt takes nothing of these scratch context registers from the code
# it interrupts and leaves nothing in them: its handlers read none of them where they start and put each back on every
# way out (needs.not_put_back), so waiting for an interrupt reads none of them and makes no function a global user of
# them, and a handler's end leaves them to nothing. A handler that is a global user of one is refused (the C's handler
# would leave the global changed). Empty: an interrupt reads all the context registers
SCRATCH_QUIET_INTERRUPTS = frozenset()
# step 7, context (sixth round): "KIND.MEMBER" of a kind of ROM_LINK_RECORDS, an unsigned 8-bit member that holds the
# low byte of the address of a value of an elements kind of the state's in one 256-byte page of the work RAM -> (that
# elements kind, the page's address) (OutRunners' output_test_output.variable: the output test's output byte, from
# 20E000): the loader puts the pointer to the value there (ram(page | byte), a ROM_MEMBER_STATE_LINK of one byte), and
# the C reads it where the original adds the page to the byte (output_bits = output->variable, not output->variable +
# 0x20E000u); a register that takes the byte and then, in the same block, the page added to it, with nothing between
# that reads or writes it, takes the sum at once (state_bytes.py). Any other read of it as a number stops the
# decompile. Empty: none
STATE_BYTE_MEMBERS = {}
# step 7, context (sixth round): function -> (R, ...): the function's parameter in R, a register of the original's, is as
# wide as the register (uint32_t), not the bits the function reads of it, where a caller passes it a variable wider than
# those bits: the C narrows it once, where the function reads it, not at each such call (OutRunners'
# test_mode_memory_test_draw(rom_check), which hands it on to test_mode_draw_texts((uint16_t)cell_value, ...), not
# test_mode_memory_test_draw((uint16_t)rom_check) at three calls). A function that takes no value in R, or that no
# caller passes a wider value in R, stops the decompile. Empty: none
CALLER_WIDE_PARAMETERS = {}
# True: a pointer that walks its records may point past its record (into the next one, or before it): the C pointer
# is at the start of the record the V70's pointer is in, steps move it by records, and a field read behind it is
# name[-k].field (time_digits_draw's digit_record). Empty: such a pointer is no walk
STATE_WALK_RECORDS = False
# True (with STATE_WALK_RECORDS): a parameter that walks its records may come in past its record's start (screen + 40,
# car_hit_box + 2): the C passes the record, and every caller's pointer has to be as far into a record of its kind.
# Empty: such a parameter is no pointer
STATE_ENTRY_OFFSETS = False
# "STRUCT.MEMBER": a count of the state's that the records after it follow (screen.hit_box_count, then car_hit_boxes),
# which the code reaches with a register it sets at the count, goes through it with a post-increment and walks the
# records with: the count by its name (screen->hit_box_count) and the register only the records' pointer, from their
# start (counted_places.py). Empty: none
STATE_COUNTS = frozenset()
# True: a call that returns a pointer to the start of a record of the state's (its result a C
# pointer to the structure) may set a pointer that walks those records: the C takes the callee's pointer
# (hit_box = player_car_write_hit_box(...), which writes a box and hands back the next one). False: such a pointer is
# no walk
STATE_WALK_HANDBACKS = False
# True: a pointer that walks the state's records goes across calls: a call that hands one back by a handback
# line's structure, or returns one, sets it (the sound program's voice, set_voice_modulation_screen_1), and
# every way of writing a function (decompile.twin, structure.join_exits) keeps pointers.py's record of where
# the registers point. False: only an array of the board's areas' is set by a call, and only with ROM fields
# do the ways keep the record
STATE_WALK_HANDED = False
# True: a pointer that walks the state's records moves by records where a register that holds a constant
# (pointers.CONSTANTS) moves it, the size of a record or a multiple (the sound program's add hl,de with de =
# 9: voice++). False: only a constant in the code itself moves it by records
STATE_WALK_HELD = False
# True: the state's paged records (pointers.PAGED: one a page long on each page) are C pointers that walk them
# where the code moves within a page or onto the next (pointers.PAGE_MOVES: ld l,n; inc l; dec l; inc h): a
# value in the page of a pointer's is that pointer's record, a field reached through it is the pointer's
# (sequence_player->delta_time_high, not z80_write8(IN_PAGE(...))). False: the page's numbers (IN_PAGE)
STATE_PAGED_WALKS = False
# True: a paged record's pointer moved by a number of pages the code works out (the Z80's add a,h; ld h,a) is the C
# pointer moved by that many records (player += (int8_t)(...): pointers.PAGE_STEPS); the pair a param line types
# as one stays whole for it (z80/pairs.py), and a handback line's may be written only in its record's byte, the
# field's the caller's. False: the page's numbers
STATE_PAGE_STEPS = False
# True: a pointer the C keeps that the code moves by a register holding a constant (pointers.CONSTANTS), a whole
# number of its records, is moved by records whether it walks them or not (the sound program's add ix,de with de = 9:
# voice++). False: only the pointers that walk their records (STATE_WALK_HELD); the rest, the address moved
STATE_HELD_MOVES = False
# True: the parameters a param line gives a structure of the state that type each other in a cycle (the sound
# program's start_sound and take_sound_command: each hands the player to the other's) are pointers, all taken as
# such once the closure of decompile.state_signatures is done and any whose uses or callers do not hold up dropped,
# until the rest hold. False: the closure's alone, which only grows
STATE_PARAM_CYCLES = False
# True: the Z80's fills of the state (a store of a byte, then a move_block from it to the byte after: LD (HL),0
# and LDIR with DE = HL + 1) are one fill_block of what they cover, typed: the thing they fill whole, whole elements of
# an array, a record's bytes from its start through a member, the state's from its start (the sound program's
# sound_reset, clear_player). False: the store and move_block(source, destination, count, 1)
STATE_FILLS = False
# True: a stack slot of memory.STATE_SLOTS that keeps a pointer's page (p & FF00, p into a paged record: ld l,0 then
# PUSH HL) keeps the record's start, a pointer to it (the sound program's step_player). False: the number
STATE_PAGE_SLOTS = False
# (function, pair): a register pair the function takes that holds a 256-byte queue of the state's (its page: a paged
# record) and the index of a place in it (its low byte), that the function and its callers hand on: the queue and
# the index apart, a pointer and a byte (z80/queues.py: the sound program's MIDI queues, DE). Empty: the pair
# whole, a number
STATE_QUEUE_PAIRS = frozenset()
# the variables of the state that hold the address of a record of one of its arrays (the sound program's next_voice,
# a voice): the C keeps a typed pointer for each in a host part (sound_host->next_voice), and the generated projection
# (z80/host_links.py: sound_project, sound_unproject) puts its address into the state's bytes and takes it back.
# Empty: none
STATE_HOST_LINKS = frozenset()
# ... and those links that hold an address a number of bytes into their record (symbols.txt: u16 STRUCT+OFFSET, the
# sound program's drum_timeout_cursor at a voice's drum_timeout): the C keeps the record's pointer, the projection
# adds the offset (host.c's link_address, link_record). False: a link only to a record's start
STATE_HOST_LINK_OFFSETS = False
# ... and those that hold a place of a table of the program's data (symbols.txt: u16 ELEMENTS, the elements of one
# table with a count: the sound program's engine_sweep_position in engine_sweep_revs), a const pointer into the table
# in the host part (z80/host_links.py). False: a link only into the state's arrays
STATE_HOST_ROM_LINKS = False
# "struct.member" -> the member of the same record that holds the bank of the window, or None: the fields of the
# records of an array of the state that hold a place of the program's data, its elements kind their target
# (symbols.txt: field ... u16 ELEMENTS, the sound program's sequence_player.position and .playlist): a const pointer
# into the data the C keeps in a host record per record (struct sequence_player_host, reached with
# sequence_player_host(player)), which the projection puts into the record's bytes as the address the original holds
# and takes back with the record's bank (z80/host_links.py). Empty: off
STATE_HOST_FIELD_LINKS = {}
# function -> "struct.member" of the function's record that holds the bank of the place a link the program's data
# holds leads to, or None for a link into the fixed part (below the window, bank 0): the 16-bit reads through a
# pointer into the data a field link holds that read a link of the data (a song's record's sequence, a playlist's
# jump), sound_data_link(place, bank) in the C, the runtime's (the place the link leads to, as the loader's tables of
# links give theirs). Needs STATE_HOST_FIELD_LINKS. Empty: none
STATE_DATA_LINKS = {}
# function -> "struct.member" that holds the bank: the functions that step a pointer into the data a field link holds
# past the end of its bank's window onto the next bank (next_sequence_byte: inc hl; ld a,h; cp $C0; ... ld h,$A0):
# the C's pointer, which runs on through the data, reaches the bank's end (position == sound_bank_end(player->bank),
# the runtime's) and the set of the high byte to the window's start goes. Needs STATE_HOST_FIELD_LINKS. Empty: none
STATE_BANK_WRAPS = {}
# the sound program's C keeps a state of its own (z80/own_state.py): plain structures with the variables it uses and its
# links as pointers in them (sound->next_voice, player->position), no host part and no projection, its fills as the
# records they clear. Needs a C without the original's time. False: the RAM the original shares, byte for byte
STATE_OWN = False
# ... and the sound program's C with the original's time and structures of its own (game_profile.SOUND_OWN_LAYOUT:
# z80/own_layout.py): its links are members of the state itself
STATE_OWN_LAYOUT = False
# structure of the state -> (the runtime's name of it, of its array): the records the game asks for its sounds through,
# which are the runtime's (sound/requests.h: sound_screens[0].command) and not the state's. Needs STATE_OWN. Empty: none
STATE_REQUESTS = {}
# variables that lie in the bytes of an array's record but are none of its fields, which the C's own state has as
# variables of its own (engine_sweep_wait, in the page of screen 1). Needs STATE_OWN. Empty: none
STATE_OWN_NAMES = frozenset()
# the sound program's LDIRs from its ROM's data (bytes a pointer the C keeps points at: a sound set of part_templates)
# into the start of a record of the state's arrays, as copies (z80/rom_moves.py: copy_from_data). False: move_block
STATE_ROM_MOVES = False
# the sound program's variables that walk bytes over an array of 16-bit values of the state (a constant address
# in the array, then one added at a time, read only as the address of a store of a byte: CC 50's bend_byte) as
# a byte offset into the array, their stores set_halfword_byte (z80/byte_walks.py). False: addresses
STATE_BYTE_WALKS = False
# a handback line of a register the function does not take, only hands back through its pointer: a result typed
# as a pointer of the line's kind, inside the function too (the sound program's load_fm_patch: register_list,
# patch_data). False: a handback line is of a register the function both takes and hands back
RESULT_HANDBACKS = False
# links the original follows while they are empty, to the data its program has at address 0: {(caller, callee):
# record}, where 'record' is the C initializer of the fields the callee reads there. The call passes that record in
# place of the NULL pointer an empty link converts to (its first argument made from a number). Empty: none
EMPTY_LINKS = {}
# the functions whose result pointers hand back places of the work RAM (the object allocate_object takes): a variable
# only they write through a result pointer (no other call, no value a call returns, no constant outside the work RAM)
# that the caller reaches the state's structures through is a typed pointer too. The call takes a number of its own,
# converted from the pointer before it and back after it, so a way the callee writes nothing leaves the pointer as it
# was. Empty: such a variable is a number, and the structure is reached by a cast of it
CONVERTED_CALL_RESULTS = frozenset()
# result parameters nothing reads taken out of the C once it is written (result_params.py): a value handed back only to
# be handed back again is dead, a plain function under the function's name is written for the calls that read few or
# none of its results, and NAME_results for the rest. False: every result a signature has stays a parameter
RESULT_PARAMS = False
# name -> (count parameter, object parameter): functions that write the object only where the count they hand
# back is not 0 (result_params.py: after a test of it, the variable's old value is read by nobody where there is one)
RESULT_ALLOCATORS = {}
# the allocators' calls as C says them (allocations.py): the calls that do not test get "allocate_object_or()".
# ALLOCATION_SPARE: (function, variable) whose first such call has no object to go on with
ALLOCATION_FORMS = False
ALLOCATION_LEAVE = None    # functions (a pattern of their names) whose unused locals stay
ALLOCATION_SPARE = frozenset()
ALLOCATION_BEFORE = ()    # (function, lines of the C before these rewrites, what is written instead)
ALLOCATION_TEXTS = ()    # the same on the finished C
ALLOCATION_DEFINES = ()    # lines game.h gets for the names ALLOCATION_TEXTS writes
# (function, parameter): what the parameter comes in with reaches nothing the function does (the reason by each)
RESULT_UNREAD = frozenset()
# functions whose text does not change: what they call keeps its signature (the plain version is then NAME_only)
RESULT_FROZEN = frozenset()
# the sound program's 16-bit places (a variable's name, or STRUCT.FIELD) the Z80 reads and writes a byte at a time
# through a register pair with nothing between, as one 16-bit access of the pair (z80/pair_accesses.py:
# engine_sweep_position, a sequence player's position and playlist). Empty: two byte accesses
STATE_PAIR_ACCESSES = frozenset()
# a register set to a constant reads as that constant where a block after its block reads or writes memory at it
# (the register alone the address), when every way into that block holds the same one (expressions.
# propagate_constants: the sound program's skip_midi_data_screen_N, whose HL holds &screen_N_midi_read for both
# its increments). False: inside each block
CONSTANTS_ACROSS = False
# the state's arrays of values (symbols.txt: var NAME[COUNT] TYPE) the C keeps typed pointers into: member -> its
# "elements" kind (state_arrays.py: uint16_t *bend_entry = &sound->screen_1_pitch_bends[channel]). Empty: none
STATE_VALUE_ARRAYS = {}
# the program ROM's tables of byte offsets to the records of an array of the state's (symbols.txt: u32 STRUCT@BASE),
# entry i record i's, that the C does without: BASE + NAME[i] is &STATE->member[i] (state_tables.py: OutRunners'
# race_copy_offsets, &game->race_copies[player]). NAME -> how the number i stays below the array's count: "proved",
# the decompiler shows it, or stops; "data", the profile's word. The entries are checked against the ROM's bytes; a
# table no read reaches a record through stops the decompile. Empty: none, the sum is printed as the original has it
# (and the same sum read as a number: address_of(&game->race_copies[player].racer_count))
STATE_OFFSET_TABLES = {}
# (function, member) -> "proved" or "data": where the function reaches a record of the state's array 'member' as the
# array's address plus the record's number shifted by the record's size and cut to 16 bits (a 16-bit shift:
# RACE_COPY_1 + (uint16_t)(player << 7)), the record by its number (&game->race_copies[player]), the cut doing nothing:
# "proved", the decompiler shows that the number shifted fits 16 bits, or stops; "data", the profile's word. A pair no
# such value is at stops it. Empty: none
STATE_SHIFTED_NUMBERS = {}
# True: in a function where a scratch context register (signatures.SCRATCH_CONTEXT) is the global variable
# (signatures.GLOBAL_USERS), a value of it that a call hands back as a C result, or that a call takes as a C argument,
# goes from function to function in C and not in the global, when every function the call may reach has the register
# as a register like the rest: variables.py makes a local of its web when nothing else in it reaches another function
# (OutRunners' player_car_move: the segment player_car_drive hands back and player_car_place_view takes). Off: such a
# web is the global variable
SCRATCH_HANDED = False
# True: the scratch context registers' masks (signatures.SCRATCH_CONTEXT: what is live where a boundary function
# ends) are proved, not taken: from nothing live there, what the boundary functions and the interrupt handlers need
# where they start, and what is read after a call through a slot, grows until it stays the same (context_masks.py),
# and that must be the masks, bit for bit, or the decompile stops. Off: the masks are the profile's word
SCRATCH_MASKS_PROVED = False
# True: in a function where a scratch context register is the global variable, a write of only the parts of it no
# boundary function's end keeps (outside signatures.SCRATCH_CONTEXT's mask, the low half of OutRunners' R12: needs
# SCRATCH_MASKS_PROVED), "R = (R & keep) | value" or "R &= keep", is a local of its own, and the global variable keeps
# the rest as it was, when nothing outside the function reads what it writes and the function reads nothing else of
# it (variables.py: sunset_fade_start's palette offset). Off: the global variable, the rest kept in C
SCRATCH_LOW_PARTS = False
# the structures of the state's records in arrays (a queue, a ring) with one ROM field each, "STRUCT.MEMBER" in
# ROM_FIELDS: the host part is an array for each of the state's, and a record of one by its number is its address in
# the C (&screen->unpack_queue[unpack_write_place]). The link may lead to the program ROM's data or to the state. Its
# bytes are the original's at all times: the C stores it through a generated host_set_STRUCT(record, link), which
# writes them too, so the projection leaves them alone, and only its way back makes the pointers (none where no
# pointer stands for what they hold). A record outside the arrays (a number past their end) has no host part: its
# link is made from its bytes when it is read. Empty: none, such an array is refused
ROM_QUEUES = frozenset()
# those of ROM_QUEUES whose code lets one record more in, past the array's end: there its bytes are those of the fields
# after the array, each written and read by its own name. Empty: none
ROM_QUEUES_PAST = frozenset()
# "STRUCT.MEMBER", a ROM field of one of ROM_QUEUES -> (the number's name, its bits): the bits above the link that its
# place holds too, a number beside the pointer in the host part (OutRunners' palette_uploads:
# host_of(upload)->colour_record and host_of(upload)->list_flag, bit 31; host_set_palette_upload(record, link, bits)).
# Empty: none
ROM_FLAGS = {}
# a structure of the program ROM's symbols.txt declares for a link that may lead to several kinds -> those kinds:
# const void * in the C, which takes and gives a pointer to any of them. Empty: none
ROM_ANY = {}
# function -> (R, N): the function, which calls nothing, takes in R, a register the whole program shares, something
# that is not what R holds everywhere else, which each caller puts there just before: in the C it is a parameter of its
# own, register N's, which neither the function nor its callers use (OutRunners' network_check_blink_text(wait_text),
# not current_object = pointer_to(wait_text_ADDRESS)). R keeps what it held, where the original leaves what the
# function made of it, so this is only for an R the program sets again before it reads it, which is the profile's word.
# Empty: none
CONTEXT_PARAMETERS = {}
# (function, kind): where a register of the function's that held a number, or a pointer to another kind, gets a pointer
# to a record (or to values) of the kind, the program ROM's, the pointer is a variable of its own (OutRunners'
# attract_lamps_update: the step's number, then &attract_lamp_steps[number]). Empty: none
ROM_OWN_POINTERS = frozenset()
# (function, kind): a temporary of the function's (a value an instruction works out once) that is a pointer the C keeps
# to a record, or to values, of the kind, the program ROM's, is that pointer (goal_actor_run's exchange of its script's
# two places). Empty: none
ROM_TEMPS = frozenset()
# (function, R): a temporary the function puts in R, a scratch register the whole program shares, and reads back from it
# in the same block, with nothing that writes R between: the C reads the temporary (OutRunners' unpack_tile_pages:
# page_list = next_entry). Empty: none
SCRATCH_KEPT = frozenset()
# function -> (R, N, ((first, after), ...)): the walks the function does in R, a scratch register the whole program shares
# (SCRATCH_CONTEXT), from the instruction at 'first' up to the one at 'after', where a block starts that each way out of
# the walk goes to: in the C the walk is in register N, which the function does not use, a variable of its own, and at
# 'after' R gets what the original leaves in it. Nothing else may come into the walk, which calls nothing (OutRunners'
# road_tiles_change_update, which goes through its data's bytes in R12). Empty: none
SCRATCH_WALKS = {}
# step 7 (g): function -> (R, N): the function holds in R, a context register the whole program shares
# (signatures.CONTEXT: OutRunners' R20, current_object), a value of its own: it sets R before it reads it, and nothing
# it calls, nor an interrupt handler where it lets them in, reads or writes R (the data flow's word, or the decompile
# stops). In the C the value is in register N, which the function does not use, a variable of its own, and at each
# way out R gets what the original leaves in it (test_mode_bookkeeping_draw_totals' pointer to the bookkeeping, not
# current_object). Empty: none
CONTEXT_WALKS = {}
# (function, R) -> NAME: the function's parameter in R, a pointer to bytes (an elements kind of one byte, its param line's)
# it reads one at a time whatever they are, is const void *NAME in the signature, which any pointer goes into as it is
# (OutRunners' crc16: crc16(signature_text, 48), crc16(settings, length)); the function's own variable is the pointer to
# the bytes. A call that gives it anything but a pointer of its own (a number) stops the decompile. Where they
# are the state's, they are the host's bytes, as a byte read by its address gives them. Empty: none
ANY_PARAMETERS = {}
# function -> (address, N): the instruction there reads out of a table, by an index in a register, the code address
# that the function jumps to (or calls), in that block or a later one. In the C register N, which the function does not use, holds
# the index, the table is read by it where the jump is, and the first register keeps what it held before, where the
# original leaves the address (jump_indexes.py; OutRunners' draw_object, init_screen). That no caller reads the address in it after
# a way out between the two is the profile's word. Empty: none
JUMP_INDEXES = {}
# function -> (address, read, R, N, KIND): the instruction at 'address' sets R to a table of the program's data that
# starts a page (its low half is 0), where R walks halfwords that are KIND's of the board's on the function's other
# way; nothing but R's low half moves in the table. In the C R is the bytes into the table there, from 0, and N, a
# number above the processor's registers, is the pointer that the instruction at 'read' and the ones after it read
# through, made there of the table by its name or of the other place (table_places.py; OutRunners' road rows, where
# each item's sprite was the frame before, or the blank places). That the walk stays in the table, and that no
# other place R holds there is below 10000, is the profile's word. Empty: none
TABLE_PLACES = {}
# an elements kind of the program ROM's -> one of the board's memories', with values as its: a parameter that points at
# the first is also given places of those memories, constant ones, with the second's macro (OutRunners' bookkeeping_copy:
# bookkeeping_defaults, or BOOKKEEPING_HALFWORDS(source)), and a string move from it takes its values (copy_table:
# rom_copies.py, with ROM_COPIES). That they are not changed by the move itself is the profile's word. Empty: none
BOARD_KIN = {}
# a pointer a call takes to a record of the program's data that can only be a place of the game's state (a record
# that a register the program shares points at, and a constant: state_places.py) is made with pointer_to(), not
# with rom_pointer(), which looks for the program's data first (OutRunners' texts in the objects). Off: rom_pointer()
STATE_PLACES = False
# the functions whose halfwords read as two bytes are put together with no cast (text[0] | (text[1] << 8u)): a byte
# moved up by 8 bits is an int that holds it, and the C's own rules make the rest of the expression unsigned where the
# function has it in one. Empty: none
BYTE_PAIRS = frozenset()
# the objects' ROM fields ("object.FAMILY.MEMBER", of ROM_FIELDS) whose place holds a link to another kind at other
# times, by another name (symbols.txt's alias line): "object.FAMILY.NAME" -> (the ROM field, what says the place holds
# NAME's link: "state", the numbers of the object's state, or "handler", the names of the functions its handler is).
# Only the object's bytes say it, so its host part is worked out from them alone, as any other ROM field's
# (OutRunners' flashing_scenery: the spawner's record in state 0, then the palettes it cycles through). The C has the
# two pointers in one slot, each by its name: a read or a store takes the one whose kind the code wants or gives, and
# stops the decompile where it is neither. The projection leaves the bytes as they are where the slot has no pointer
# (a place no such link is in: they stay what the code wrote), so the C may not store NULL there. Empty: none
ROM_ALIASES = {}
# "KIND.MEMBER" (a 32-bit member of a kind of ROM_LINK_RECORDS, beside its record's one function member): the name of
# the pointer the loader makes of it, the link as the objects of the function's family keep it at that place of theirs
# when they start (object_link, in the projection: a native record or the program's data in place; none where they
# keep none there, or the number is no link). With the member's own name the pointer takes its place; with another the
# number stays beside it (OutRunners' road object stream: most often the object's record, for one handler a number),
# and where the code stores the member into an object the C stores both, the number in its bytes and the pointer in
# the slot of its host part (host_of(object)->parameter). One place of struct object in a game. Empty: none
ROM_OBJECT_LINKS = {}
# the code stores the links of ROM_OBJECT_LINKS at several places of struct object, each member's at one (OutRunners'
# parameter, and list_data for the lists of objects: host_of(object)->list_data = pair->data): its descriptor says
# which, the last thing in it, and the loader gives it to object_link(function, place, address). A member whose
# pointer is alone, with no number beside it, may go into an object whatever its family is: the profile's word that
# each function beside one keeps a link there (a number would be lost). Off: one place, object_link(function, address)
ROM_OBJECT_PLACES = False
# the elements kinds (signed values of the program ROM's; or a record of one link, of ROM_LINK_MIXED, which is that
# number where it is no link, and none of them 0) of which a negative value is how many bytes back, from right
# after it, the walk of the list goes on, always whole values (OutRunners' flashing_scenery_palettes): where the code
# adds such a value to the pointer it read it through, and the one test on the way says it is negative, the C moves the
# pointer by values (palettes -= (0u - element) / 2u), not through its address. Empty: none
ROM_BACK_LISTS = frozenset()
# a switch (or a call) on a code address read out of a jump table by an index goes on the index, not on the
# addresses, in two more cases than without it: the call's table is read in its block (OutRunners' road object
# stream's command), or the switch's or the call's table is read in the block before, with nothing between that
# writes memory or the registers the index reads (draw_object's draw mode). Off: those are on the addresses. The
# sound program's (game_profile's SOUND_INDEX_SWITCHES): its tables of 16-bit code addresses, read by its table
# reader, which the JP (HL) after it jumps through (z80/links.inline_reads: playlist_command's command)
INDEX_SWITCHES = False
# the program ROM's tables that hold only code: a named table of 32-bit elements with a count, every word the
# entry of a function the state's code fields may hold. The C keeps them as arrays of the functions'
# numbers (enum game_function) in table.c, not as tables the assets supply. Needs CODE_FIELDS. False: off
CODE_TABLES = False
# the elements kind (pointers.ELEMENTS) through which the C reads the program ROM's lists of code: a 32-bit
# count, then that many functions (a data label, and a described table of the functions at +4). The C
# keeps them as arrays (the count, then the functions' numbers) in table.c, and the pointers into them as
# pointers of this kind. Needs CODE_TABLES. None: off
CODE_LIST_ELEMENTS = None
HARDWARE = [(0x300000, 0x320000, "VIDEO"), (0x400000, 0x420000, "SPRITE_RAM"), (0x500000, 0x500010, "SPRITE_CONTROL"),
            (0x600000, 0x610000, "PALETTE"), (0x610000, 0x620000, "MIXER"), (0x700000, 0x702000, "SOUND"),
            (0xC00000, 0xC00080, "IO"), (0xD00000, 0xD00010, "IRQ"), (0xD80000, 0xD80010, "RANDOM")]


def work_ram(address):
    return WORK_RAM[0] <= address < WORK_RAM[1]


def program_rom(address):
    return any(start <= address < end for start, end in ROM_AREAS)


def own_copy(address):
    """A ROM address at the copy the program's tables are named by; any other address as it is."""
    if program_rom(address):
        found = CANONICAL(address)
        return found if found is not None else address
    return address


def hardware_area(address):
    for start, end, name in HARDWARE:
        if start <= address < end:
            return name
    return None


def plain_hardware(address):
    """True for an address in a memory of the board the code uses as plain memory (PLAIN_HARDWARE)."""
    return hardware_area(address) in PLAIN_HARDWARE


def bus_only(address, bits):
    end = address + bits // 8
    return any(address < stop and start < end for start, stop in BUS_ONLY)


def constant_address(expression):
    """The address an expression always gives (24 bits), or None."""
    if isinstance(expression, ir.Const):
        return expression.value & ADDRESS_MASK
    return None


def based(expression):
    """(constant base, rest) for "base + rest", or None. A table of the program ROM can be in the middle of
    the sum: "a + table + b" is the table and a + b ((uint16_t)(stage x 0xC) + player_palette_lists + kind x 4)."""
    if isinstance(expression, ir.Op) and expression.name == "add":
        left, right = expression.args
        if isinstance(left, ir.Const) and not isinstance(right, ir.Const):
            return left.value & ADDRESS_MASK, right
        if isinstance(right, ir.Const) and not isinstance(left, ir.Const):
            return right.value & ADDRESS_MASK, left
        for inner, other in ((left, right), (right, left)):
            parts = based(inner) if isinstance(inner, ir.Op) and inner.bits == expression.bits else None
            if parts is not None and program_rom(parts[0]) and not isinstance(other, ir.Const):
                return parts[0], ir.op("add", (parts[1], other), expression.bits)
    return None


def paged(expression):
    """(base, rest) for "page | (uint16_t)(low + rest)": a table read with 16-bit arithmetic in the 64 KB page
    it is in (the code adds the index to the low half of a register that holds the page), or None."""
    if not PAGED or not (isinstance(expression, ir.Op) and expression.name == "or"):
        return None
    for page, low in (expression.args, reversed(expression.args)):
        if not isinstance(page, ir.Const) or page.value & 0xFFFF:
            continue
        narrow = False
        while isinstance(low, ir.Op) and low.name in ("zext", "fits", "trunc"):
            narrow = narrow or (low.args[0].bits if low.name == "zext" else low.bits) <= 16
            low = low.args[0]
        if isinstance(low, ir.Op) and low.name == "add" and (narrow or low.bits <= 16):
            parts = based(low)
            if parts is not None:
                return (page.value | parts[0]) & 0xFFFFFF, parts[1]
    return None


def table_index(rest, bits):
    """True if "base + rest" reads an element of a table or array at 'base': the index is small, or scaled by
    the size of the elements."""
    index = element_index(rest, bits)
    if index is not None and bits > 8 and index is not rest:
        return True
    return small(index if index is not None else rest)


def element_index(rest, bits):
    """The element number when 'rest' is a byte offset into an array of 'bits'-wide elements, or None: a
    multiple of the size, or a sum of them (the sum of their quotients: (uint16_t)(stage x 0xC) / 4 + kind
    in a table of longs, the cut keeping it a multiple of 4)."""
    size = bits // 8
    if size == 1:
        return rest
    if isinstance(rest, ir.Op) and rest.name == "add":
        parts = [element_index(arg, bits) for arg in rest.args]
        if all(part is not None for part in parts):
            return ir.op("add", tuple(parts), rest.bits)
        return None
    found = pointers.narrow_count(rest, size) or whole_elements(rest, bits)
    if found is not None:
        return found
    if not isinstance(rest, ir.Const) and size & (size - 1) == 0 \
            and pointers.low_zeros(rest, {}) >= size.bit_length() - 1 and small(rest):
        # a small value known to be a multiple of the size (a cut product: (uint16_t)(x * 0xC) of longs)
        return ir.op("udiv", (rest, ir.Const(size, rest.bits)), rest.bits)
    return None


def whole_elements(rest, bits):
    """The element number of a byte offset worked out as so many elements times their size, or None."""
    size = bits // 8
    if isinstance(rest, ir.Op) and rest.name == "mul":
        for value, other in ((rest.args[1], rest.args[0]), (rest.args[0], rest.args[1])):
            if isinstance(value, ir.Const) and value.value == size:
                return other
            if isinstance(value, ir.Const) and value.value > size and value.value % size == 0:
                # (so many elements of a row: index * 8 bytes in a table of longs is element index * 2)
                return ir.op("mul", (other, ir.Const(value.value // size, other.bits)), rest.bits)
    if isinstance(rest, ir.Op) and rest.name == "shl" and isinstance(rest.args[1], ir.Const) \
            and 1 << rest.args[1].value == size:
        return rest.args[0]
    # (a chain of constant factors: x * 2 * 2 is element x of a table of longs)
    factor, base = 1, rest
    while isinstance(base, ir.Op) and base.bits == rest.bits and base.name == "mul" \
            and isinstance(base.args[1], ir.Const):
        factor, base = factor * base.args[1].value, base.args[0]
    return base if factor == size and base is not rest else None


def signed_number(index):
    """True for an index that is a signed byte or halfword, widened: a number, not an address."""
    return isinstance(index, ir.Op) and index.name == "sext" and index.args[0].bits <= 16


def small(index):
    """True for an index that cannot be negative or huge: a zero-extended byte or halfword."""
    if isinstance(index, ir.Const):
        return index.value < 0x10000
    if isinstance(index, ir.Op):
        if index.name in ("zext", "fits") and index.args[0].bits <= 16:
            return True
        if index.name == "fits" and index.bits <= 16:
            return True
        if index.name == "and" and any(isinstance(arg, ir.Const) and arg.value < 0x10000 for arg in index.args):
            return True
    if isinstance(index, ir.Load) and index.bits <= 16:
        return True
    if isinstance(index, ir.Op) and index.name in ("add", "mul", "udiv") and all(small(arg) for arg in index.args):
        return True    # (two such values added, or one scaled by a constant: still no address)
    if isinstance(index, ir.Op) and index.name == "trunc" and index.bits <= 16:
        return True
    return False



def below_pairs(above, size, under):
    """[(block above, block below)] of STATE_BLOCKS' members for a structure 'above' with 'under' 'size' bytes below
    it (pointers.BELOW); None where a block of it has no block of one record of 'under' there."""
    blocks = {address: (member, struct, count) for address, member, struct, count in STATE_BLOCKS}
    pairs = []
    for address, member, struct, count in STATE_BLOCKS:
        if struct != above:
            continue
        found = blocks.get(address - size)
        if count != 1 or found is None or found[1] != under or found[2] != 1:
            return None
        pairs.append((member, found[0]))
    return pairs or None


def below_functions():
    """ram.h's UNDER_of(above) for each pair of pointers.BELOW (STATE_BELOW): the block below the block the pointer
    points at; board_outside for any other place."""
    if not STATE_BELOW:
        return []
    lines = []
    for above, (size, under) in sorted(pointers.BELOW.items()):
        pairs = below_pairs(above, size, under)
        lines += ["", f"/* the struct {under} below a struct {above} of the state's, 0x{size:X} bytes below it */",
                  f"static inline struct {under} *{under}_of(const struct {above} *{above})", "{"]
        for member, below in pairs:
            lines += [f"\tif ({above} == &{STATE}->{member})", f"\t\treturn &{STATE}->{below};"]
        lines += [f"\tboard_outside(address_of({above}));", "}"]
    return lines

class Item:
    def __init__(self, address, name, bits, signed=False):
        self.address = address
        self.name = name
        self.bits = bits
        self.signed = signed
        self.indexed = False
        self.count = None     # an array's number of elements (symbols.txt: var NAME[COUNT])
        self.unnamed = False  # a name the decompiler made up for an address symbols.txt names nothing at
        self.state = False    # a variable of the game's state, a field of STATE's structure
        self.host = False     # ... kept in the host's memory, a field of HOST's structure
        self.area = None      # a variable of a memory of the board: the pointer to its area (BOARD_AREAS)

    @property
    def c(self):
        """The item as the C names it: a variable of the game's state as its field (game->frame_count), one of
        an area of the board as the area's (video->video_control), anything else by its name."""
        if self.host:
            return f"{HOST}->{self.name}"
        if self.area is not None:
            return f"{self.area}->{self.name}"
        return f"{STATE}->{self.name}" if self.state else self.name


# {address: where its data ends} of the data labels (data_names) whose end is known; what the code reads inside one
# is a place in it (Memory.within), with no made up name of its own. None: of none
LABEL_ENDS = None


def item_members(items, blocks, end):
    """(address, size, declaration, name) of variables at their places in a structure of memory: an array the
    code indexes with no count of its own runs as far as the next name, or the end of the block it is in, or
    'end'."""
    starts = sorted({block[0] for block in blocks} | {item.address for item in items})
    members = []
    for item in items:
        kind = TYPES[item.bits][1:] if item.signed else TYPES[item.bits]
        count = item.count
        if item.indexed and count is None:
            limit = next((address for address in starts if address > item.address), end)
            for address, size, _, _ in blocks:
                if address <= item.address < address + size:
                    limit = min(limit, address + size)
            count = max((limit - item.address) // (item.bits // 8), 1)
        members.append((item.address, item.bits // 8 * (count if item.indexed else 1),
                        f"{kind} {item.name}" + (f"[0x{count:X}]" if item.indexed else "") + ";", item.name))
    return members


def laid_out(struct, start, end, members):
    """The C lines of a packed structure 'struct' of the memory from 'start' to 'end' with its 'members' at their
    places, (address, size, declaration, name): the ones that share bytes in a union, each at its place in it,
    and padding between."""
    clusters = []    # [first, end, members]: places that share bytes
    for member in sorted(members, key=lambda member: (member[0], -member[1])):
        if clusters and member[0] < clusters[-1][1]:
            clusters[-1][1] = max(clusters[-1][1], member[0] + member[1])
            clusters[-1][2].append(member)
        else:
            clusters.append([member[0], member[0] + member[1], [member]])
    lines = ["#pragma pack(push, 1)", f"struct {struct}", "{"]
    position = start
    for first, last, found in clusters:
        if first > position:
            lines.append(f"\tuint8_t pad_{position:0{ADDRESS_DIGITS}X}[0x{first - position:X}];")
        if len(found) == 1:
            lines.append("\t" + found[0][2])
        else:
            # the union's ways of reading those bytes: each the places that follow one another without
            # sharing any (an array, and beside it the names of its bytes one after another)
            ways = []
            for member in found:
                way = next((way for way in ways if member[0] >= way[-1][0] + way[-1][1]), None)
                if way is None:
                    ways.append([member])
                else:
                    way.append(member)
            lines += ["\tunion", "\t{"]
            for way in ways:
                if len(way) == 1 and way[0][0] == first:
                    lines.append("\t\t" + way[0][2])
                    continue
                lines += ["\t\tstruct", "\t\t{"]
                place = first
                for address, size, declaration, name in way:
                    if address > place:
                        lines.append(f"\t\t\tuint8_t pad_to_{name}[0x{address - place:X}];")
                    lines.append("\t\t\t" + declaration)
                    place = address + size
                lines.append("\t\t};")
            lines.append("\t};")
        position = last
    if position < end:
        lines.append(f"\tuint8_t pad_{position:0{ADDRESS_DIGITS}X}[0x{end - position:X}];")
    return lines + ["};", "#pragma pack(pop)"]


def byte_lanes(members, items):
    """'members' (item_members()) of a memory that keeps 16-bit words in the host's order with each byte variable
    made one of the two of its word: BYTE_LANES(even, odd) puts them in the order of the host's lanes."""
    widths = {item.name: item for item in items}
    words = {}
    kept = []
    for member in members:
        item = widths[member[3]]
        if item.bits != 8:
            kept.append(member)
            continue
        if item.indexed:
            raise SystemExit(f"BOARD_AREAS: {item.name} is an array of bytes in a memory of 16-bit words")
        words.setdefault(member[0] & ~1, {})[member[0] & 1] = member
    for word, pair in sorted(words.items()):
        halves = [pair[lane][2] if lane in pair else f"uint8_t pad_{word + lane:0{ADDRESS_DIGITS}X};"
                  for lane in (0, 1)]
        name = "_".join(pair[lane][3] for lane in sorted(pair))
        kept.append((word, 2, f"BYTE_LANES({halves[0]}, {halves[1]})", name))
    return kept


class Memory:
    def __init__(self, names, accesses, data_names=None, own=None, layouts=None):
        """'names': disassemble.Names; 'accesses': (address expression, bits) of every read and write;
        'data_names': {address: name} of the data labels symbols.txt has (tables of code addresses), which
        name the tables that start there; 'own': {family: accesses} of the reads and writes a family of
        functions makes of work RAM it names its own way (scoped global): an indexed one makes the family's
        variable an array, and leaves alone the variable the rest of the program knows there."""
        self.within = {}      # address of a read inside a table (LABEL_ENDS) -> the table's address
        self.label_ends = dict(LABEL_ENDS or {})
        self.variables = {}
        self.layouts = layouts
        self.tables = {}
        self.hardware = {}
        # where a list walk starts: a structure there would have the list's head as one of its fields
        self.anchors = dict(getattr(names, "anchors", {}))
        self.overlays = {}    # (address, bits) -> Item: a narrower name for a variable's first bytes
        self.scoped = {}      # family -> {address: Item}: work RAM a family of functions uses its own way
        self.scoped_overlays = {}    # family -> {(address, bits): Item}: a narrower name for its first bytes
        for (struct, family), found in names.scoped.items():
            if struct == "global":
                self.scoped[family] = {address: Item(address, name, *SIGNED[kind])
                                       for address, (name, kind) in found.items()}
        for (struct, family), found in getattr(names, "scoped_overlays", {}).items():
            if struct == "global":
                self.scoped_overlays[family] = {(address, bits): Item(address, name, *SIGNED[kind])
                                                for (address, bits), (name, kind) in found.items()}
        for (struct, address, bits), (name, kind) in names.overlays.items():
            if struct == "global":
                self.overlays[(address, bits)] = Item(address, name, *SIGNED[kind])
        for address, (name, kind) in names.variables.items():
            bits, signed = SIGNED[kind]
            self.variables[address] = Item(address, name, bits, signed)
            count = getattr(names, "counts", {}).get(address)
            if count is not None:
                self.variables[address].count = count
                self.variables[address].indexed = True
        for address, (name, kind) in names.tables.items():
            bits, signed = SIGNED[kind]
            self.tables[address] = Item(address, name, bits, signed)
            count = getattr(names, "counts", {}).get(address)
            if count is not None:
                self.tables[address].count = count
                self.tables[address].indexed = True
        for address, (name, kind) in names.hardware.items():
            self.hardware[address] = Item(address, name, SIGNED[kind][0])

        widths = {"variables": {}, "tables": {}, "hardware": {}}
        indexed = set()
        board_indexed = set()
        # the tables of records (pointers.py reads them by name and field): no plain table of their own
        records = [(address, address + names.structs[struct])
                   for address, (_, struct) in getattr(names, "record_tables", {}).items()]
        for address_expression, bits in accesses:
            if bits not in TYPES:
                continue
            value = constant_address(address_expression)
            parts = (based(address_expression) or paged(address_expression)) if value is None else None
            if parts is not None:
                if not table_index(parts[1], bits):
                    continue    # maybe a pointer and a displacement (access() keeps it on the bus)
                if PLAYER_FIELDS and PLAYER_FIELDS[0] <= parts[0] < PLAYER_FIELDS[1]:
                    continue    # a field of the player blocks, reached by the player's number (pointers.py)
                value = parts[0]
            if value is None:
                continue
            value = own_copy(value)
            if value not in self.tables and any(start <= value < end for start, end in records):
                continue    # (a column of a table of records gets no table without a name of its own)
            where = "variables" if work_ram(value) else "tables" if program_rom(value) else \
                "hardware" if hardware_area(value) else None
            if where == "hardware" and parts is not None and plain_hardware(value):
                board_indexed.add(value)    # (a variable of the board's plain memories, by a number)
                continue
            if where is None or (where == "hardware" and parts is not None):
                continue
            if where in ("variables", "hardware") and self.layouts is not None and self._in_block_field(value, bits):
                continue
            if where == "hardware" and array_value(value) is not None:
                continue    # (a value of an array of the board's areas: the array's)
            widths[where].setdefault(value, Counter())[bits] += 1
            if parts is not None:
                indexed.add(value)
        self.reached = widths["variables"]    # address -> Counter of the bits read or written there (HOST_CLEARS)
        self.add_unnamed(self.variables, widths["variables"], lambda address: f"unk_{address:0{ADDRESS_DIGITS}X}")
        data_names = data_names or {}
        self.data_names = data_names    # (labelled())
        self.add_unnamed(self.tables, widths["tables"],
                         lambda address: data_names.get(address, f"rom_{address:0{ADDRESS_DIGITS}X}"),
                         lambda address, counts: self.add_within(address, counts, data_names))
        self.add_unnamed(self.hardware, widths["hardware"],
                         lambda address: f"{hardware_area(address)}_{address:0{ADDRESS_DIGITS}X}")
        # the board's plain memories: variables of the board, not registers
        # (an odd address of a memory of HALF_AREAS holds no byte of it: a name there stays a register)
        self.board = {address: self.hardware.pop(address) for address in list(self.hardware)
                      if plain_hardware(address) and not (hardware_area(address) in HALF_AREAS and address & 1)}
        # the values of an array of ARRAY_NAMES that symbols.txt names: the numbers of the array's values
        array_names.clear()
        for address in sorted(self.board):
            found = array_value(address)
            if found is not None and found[1] in ARRAY_NAMES:
                array_names[address] = self.board.pop(address).name
        for address in board_indexed & set(self.board):
            self.board[address].indexed = True
        for address, item in self.board.items():
            area = BOARD_AREAS.get(hardware_area(address))
            if area is not None:
                item.area = area[0]
        for address in indexed:
            for items in (self.variables, self.tables):
                if address in items:
                    items[address].indexed = True
        for family, found in (own or {}).items():
            items = self.scoped.get(family, {})
            for address_expression, bits in found:
                parts = based(address_expression)
                if parts is not None and parts[0] in items and table_index(parts[1], bits):
                    items[parts[0]].indexed = True
        if STATE is not None:
            for item in self.state_items():
                item.state = True
        if HOST is not None:
            self.mark_host()
        # address -> (name, words): the program ROM's tables of code (memory.CODE_TABLES), which are no asset
        self.code_tables = {}

    def state_items(self):
        """The work RAM's variables under every name: the program's, the narrower ones over their first
        bytes, and the ones a family of functions gives the places it uses its own way."""
        found = list(self.variables.values()) + list(self.overlays.values())
        for items in list(self.scoped.values()) + list(self.scoped_overlays.values()):
            found += list(items.values())
        return [item for item in found if work_ram(item.address)]

    def mark_host(self):
        """The variables HOST_VARIABLES names as kept in the host's memory: each a variable of the work RAM that
        shares no byte with another name (a narrower one over it, a family's own)."""
        items = self.state_items()
        size = lambda item: item.bits // 8 * ((item.count or 1) if item.indexed else 1)
        for name in sorted(HOST_VARIABLES):
            item = next((item for item in items if item.name == name), None)
            if item is None:
                raise SystemExit(f"HOST_VARIABLES: no variable {name} in the work RAM")
            if item.indexed and item.count is None:
                raise SystemExit(f"HOST_VARIABLES: {name} is an array with no count of its own")
            for other in items:
                if other is not item and other.address < item.address + size(item) \
                        and item.address < other.address + size(other):
                    raise SystemExit(f"HOST_VARIABLES: {name} shares bytes with {other.name}")
            item.host = True

    def _in_block_field(self, address, bits):
        """Whether the 'bits' at a constant address inside a block of STATE_BLOCKS or BOARD_BLOCKS (structure
        not None) are named by the block's layout (_block_has_field): the block's member path names them, so
        Memory adds no unnamed item for them."""
        for block_addr, member, structure, count in all_blocks():
            if structure is None:
                continue
            block_size = pointers.STRUCTS.get(structure, 0)
            if block_size == 0 or not (block_addr <= address < block_addr + block_size * count):
                continue
            if self._block_has_field(structure, (address - block_addr) % block_size, bits):
                return True
        return False

    def _scalar_at(self, struct, pos):
        """The size in bytes of the scalar field or array element that starts exactly at 'pos' in
        'struct', or None if 'pos' is not the start of such an item (e.g. it is inside a nested
        member)."""
        nested = self.layouts.nested.get(struct, {})
        for nest_offset, (name, nest_struct, count) in nested.items():
            nest_size = pointers.STRUCTS.get(nest_struct, 0)
            if nest_size == 0:
                continue
            if nest_offset <= pos < nest_offset + nest_size * count:
                return None
        found = self.layouts.lookup(struct, pos) or pointers.array_holding(struct, pos)
        if found is None:
            return None
        field_offset, field_bits = found
        elem_size = field_bits // 8
        if pos == field_offset:
            return elem_size
        if (pos - field_offset) % elem_size != 0:
            return None
        count = self.layouts.array_count(struct, field_offset)
        if count is None or (pos - field_offset) // elem_size >= count:
            return None
        return elem_size

    def _block_has_field(self, struct, offset, bits):
        """Whether the bits // 8 bytes at 'offset' of the layout 'struct' are named by the layout,
        descending through nested structures, so that no unnamed item is made for them: a field or an
        array element of exactly 'bits' there, or whole fields or elements laid end to end over them,
        the first one starting at 'offset' (a halfword over two bytes of an array, read as each by its
        path), none of them inside a nested member."""
        nested = self.layouts.nested.get(struct, {})
        for nest_offset, (name, nest_struct, count) in nested.items():
            nest_size = pointers.STRUCTS.get(nest_struct, 0)
            if nest_size == 0:
                continue
            if not (nest_offset <= offset < nest_offset + nest_size * count):
                continue
            return self._block_has_field(nest_struct, (offset - nest_offset) % nest_size, bits)
        end = offset + bits // 8
        place = offset
        while place < end:
            size = self._scalar_at(struct, place)
            if size is None or place + size > end:
                return False
            place += size
        return True

    def add_unnamed(self, items, widths, name_of, add_within=None):
        for address, counts in sorted(widths.items()):
            if address in items or self.inside(items, address) is not None or self.element(items, address):
                if add_within is not None and address not in items:
                    self.add_element(address)
                continue
            if add_within is not None and add_within(address, counts):
                continue
            bits = max(counts, key=lambda width: (counts[width], -width))
            items[address] = Item(address, name_of(address), bits)
            items[address].unnamed = True

    def add_within(self, address, counts, data_names):
        """True if 'address', which would get a made up name, is inside the data of a label of 'data_names', before
        its end (label_ends). Then it is a place in the label's table, which is made here, as wide as most of the
        reads ('counts'), if nothing reads it at its start. Only where a read starts counts: how far it goes is for
        what reads it by its name to prove (an index can take it past the end too)."""
        start = max((label for label in self.label_ends if label <= address), default=None)
        if address in data_names or start not in data_names or address >= self.label_ends[start]:
            return False
        if start not in self.tables:
            item = self.tables[start] = Item(start, data_names[start], max(counts, key=lambda width: (counts[width], -width)))
            item.unnamed = item.indexed = True
        self.within[address] = start
        return True

    def add_element(self, address):
        """Notes an address read inside a table with a number of elements, with LABEL_ENDS: it is written as a place
        in it (place_within) where it is read by its address. What reads it by its name is as without this."""
        found = self.element(self.tables, address) if LABEL_ENDS is not None else None
        if found is not None:
            self.within[address] = found[0].address

    def labelled(self, address):
        """(name, start) of the program ROM's table or data label that 'address' starts, or falls inside the data of;
        None else (also for a table of code and for a table of the loader's pointers, which are not the ROM's bytes)."""
        item, start = self.tables.get(address), address
        if item is None and address not in self.data_names:
            found = self.element(self.tables, address)    # (inside an array, or a label's data: place_within)
            if found is not None:
                item, start = found[0], found[0].address
            else:
                start = max((label for label, end in self.label_ends.items() if label <= address < end), default=None)
                item = self.tables.get(start)
        name = item.name if item is not None else self.data_names.get(start)
        if name is None or start in self.code_tables or name in pointers.LINK_TABLES:
            return None
        return name, start

    def place_within(self, address):
        """(table, how many bytes into it) for an address read inside a label's data or inside a table with a number
        of elements (within), or None."""
        item = self.tables.get(self.within.get(address))
        return (item, address - item.address) if item is not None else None

    def drop_unread(self, texts):
        """Forgets the variables and tables with a made-up name (unk_208001, rom_000001) that none of the C
        'texts' reads: their accesses turned out to be something else, a field a pointer reaches (the screen's
        block at 208000) or a table and an index into it, and nothing is left for the name to declare, nor
        for the runtime to load."""
        words = set()
        for text in texts:
            words.update(re.findall(r"\w+", text))
        for items in (self.variables, self.tables):
            for address in [address for address, item in items.items()
                            if item.unnamed and item.name not in words and f"{item.name}_ADDRESS" not in words]:
                del items[address]

    def element(self, items, address):
        """(array, element number, byte into it) when 'address' falls in an array symbols.txt gives the number
        of elements of (var NAME[COUNT]), past its first element's start, or is read inside a label's data
        (place_within: a table that may have no number of elements); or None."""
        for item in items.values():
            if item.count is not None and item.address < address < item.address + item.count * (item.bits // 8):
                return (item,) + divmod(address - item.address, item.bits // 8)
        place = self.place_within(address) if items is self.tables else None
        return None if place is None else (place[0],) + divmod(place[1], place[0].bits // 8)

    @staticmethod
    def inside(items, address):
        """An item that 'address' falls inside of (not at its start), or None."""
        for start in range(address - 1, address - 4, -1):
            item = items.get(start)
            if item is not None and not item.indexed and start + item.bits // 8 > address:
                return item
        return None

    # ---- what the printer asks ----

    def scalar(self, items, address, bits):
        item = items.get(address)
        if item is not None:
            name = f"{item.c}[0]" if item.indexed else item.c
            overlay = self.overlays.get((address, bits)) if items is self.variables else None
            if item.bits != bits and overlay is not None:
                return overlay.c
            return name if item.bits == bits else cprint.part(bits, name, 0, item.bits, item.signed)
        outer = self.inside(items, address)
        if outer is not None:
            return cprint.part(bits, outer.c, address - outer.address, outer.bits, outer.signed)
        found = self.element(items, address)
        if found is not None and found[0].count is None:
            return self.read_within(address, bits)
        if found is not None:
            array, number, byte = found
            name = f"{array.c}[{number}]"
            return name if byte == 0 and bits == array.bits else cprint.part(bits, name, byte, array.bits, array.signed)
        return None

    def read_within(self, address, bits, index=None):
        """The C for a read of 'bits' at a place in a label's data (place_within), and the text 'index' more bytes:
        by the bytes from the table's start (its elements may not start there, and nothing says how many it has)."""
        item, offset = self.place_within(address)
        offset = f"0x{offset:X}u" + (f" + {added(index)}" if index is not None else "")
        return f"TABLE{bits}({item.name}, {offset})" if LOADED_TABLES else f"{ROM_MACRO}{bits}({item.name}_ADDRESS + {offset})"

    def access(self, address, bits, index_text, indexed=False, signed_text=None):
        """C for an access of 'bits' at 'address' (an IR expression): (text, signed, is RAM) or None. The
        text is an lvalue for work RAM and an rvalue for the ROM. 'index_text' prints an index, 'signed_text'
        a signed one as the number it is. With 'indexed', what is added to the constant is an index whatever
        its size (a pointer to a variable moved by it: no pointer of its own)."""
        if bits not in TYPES:
            return None
        value = constant_address(address)
        if value is not None:
            value = own_copy(value)
            if plain_hardware(value):
                text = self.scalar(self.board, value, bits)
                if text is None:
                    return None
                item = self.board.get(value)
                return text, item is not None and item.signed and item.bits == bits, True
            for items, ram in ((self.variables, True), (self.tables, False)):
                if (work_ram(value) if ram else program_rom(value)):
                    text = self.scalar(items, value, bits)
                    if text is None:
                        return None
                    item = items.get(value)
                    overlay = self.overlays.get((value, bits)) if ram else None
                    if item is not None and item.bits != bits and overlay is not None:
                        return text, overlay.signed, ram
                    return text, item is not None and item.signed and item.bits == bits, ram
            return None
        parts = based(address) or paged(address)
        if parts is None:
            return None
        base, rest = parts
        base = own_copy(base)
        # "constant + register" is a table and an index only when the index is small, or scaled by the size
        # of the table's elements; a register that may hold anything could be a pointer with a
        # displacement, and that read stays on the bus
        index = element_index(rest, bits)
        centered = not indexed and not table_index(rest, bits)
        if centered and not signed_number(index):
            return None
        indexed_value = self.indexed_value(base, rest, bits, index_text, indexed or not centered)
        if indexed_value is not None:
            return indexed_value
        ram = work_ram(base)
        board = plain_hardware(base) and base in self.board
        if not ram and not board and (not program_rom(base) or base + index_limit(rest) * (bits // 8) >= ROM_AREAS[0][1]):
            return None
        items = self.variables if ram else self.board if board else self.tables
        lvalue = ram or board
        ram_macro = BOARD_MACRO if board else RAM_MACRO
        loaded = rest
        while isinstance(loaded, ir.Op) and loaded.name in ("zext", "fits"):
            loaded = loaded.args[0]
        if base == VARIABLES and isinstance(loaded, ir.Load):
            # R25 plus an offset the code reads from a table (direction_to_player_offsets): the variable
            # that many bytes into the variables
            return f"RAM{bits}(GAME_VARIABLES + {added(index_text(rest))})", False, True
        if centered and (base in items or self.element(items, base) is None):
            return None    # (a signed number only from an element past an array's first, below)
        if base not in items:
            found = self.element(items, base)
            if found is not None and found[0].count is None:
                return None if centered else (self.read_within(base, bits, index_text(rest)), False, False)
            following = items.get(base + bits // 8)
            if found is None and following is not None and following.bits == bits and index is not None:
                # one element before an array, where the code counts from 1 (car_numbers[players_left - 1])
                before = ir.op("sub", (index, ir.Const(1, index.bits)), index.bits)
                return f"{following.c}[{index_text(before)}]", following.signed, lvalue
            if found is None:
                return None
            # an index from an element of an array past its first (the scrolls of the second tile layer), a
            # signed one too from its middle (steer_frames_by_steering[64 + steering])
            array, number, byte = found
            if byte == 0 and index is not None and array.bits == bits:
                text = (signed_text or index_text)(index) if centered else index_text(index)
                return f"{array.c}[{number} + {added(text)}]", array.signed, lvalue
            if centered:
                return None
            narrow = element_index(rest, array.bits) if byte == 0 and array.bits < bits and lvalue else None
            if narrow is not None:
                # several elements at once, as the original's one wider access (AS32(video_registers[32 +
                # index * 2u]): two halfword registers cleared together)
                return (cprint.part(bits, f"{array.c}[{number} + {added(index_text(narrow))}]", 0, array.bits, array.signed),
                        False, lvalue)
            if LOADED_TABLES and not lvalue:
                return f"TABLE{bits}({array.name}, 0x{base - array.address:X}u + {added(index_text(rest))})", False, False
            macro = (ram_macro if lvalue else ROM_MACRO) + str(bits)
            return f"{macro}({array.name}_ADDRESS + 0x{base - array.address:X}u + {added(index_text(rest))})", False, lvalue
        item = items[base]
        if base == VARIABLES:
            macro = (ram_macro if lvalue else ROM_MACRO) + str(bits)
            return f"{macro}(GAME_VARIABLES + {added(index_text(rest))})", False, lvalue
        if index is not None and item.bits == bits:
            return f"{item.c}[{index_text(index)}]", item.signed, lvalue
        narrow = element_index(rest, item.bits) if item.bits < bits and lvalue else None
        if narrow is not None:
            # several elements at once from its first on, as the original's one wider access (a layer's 16.16
            # scroll into the video's two halfword registers, NBG0_SCROLL_X[layer * 2u] and the next)
            return cprint.part(bits, f"{item.c}[{index_text(narrow)}]", 0, item.bits, item.signed), False, lvalue
        if LOADED_TABLES and not lvalue:
            # a loaded table read at another width than its elements': by its name and the offset in bytes
            return f"TABLE{bits}({item.name}, {index_text(rest)})", False, False
        macro = (ram_macro if lvalue else ROM_MACRO) + str(bits)
        start = "GAME_VARIABLES" if base == VARIABLES else f"{item.name}_ADDRESS"
        return f"{macro}({start} + {added(index_text(rest))})", False, lvalue

    @staticmethod
    def indexed_value(base, rest, bits, index_text, counted):
        """BOARD_INDEXED_VALUES: (text, signed, True) of an access of 'bits' at 'base', a value of an array of
        BOARD_BLOCKS (not of HALF_AREAS), plus 'rest', a number of its values the code works out ('counted': an index,
        not a displacement): video->registers[nbg0_scroll_x + running_layer * 2u]; a wider access its values from it
        on, as one (AS32(...), which element_run splits). None for any other access."""
        found = array_value(base) if BOARD_INDEXED_VALUES and counted else None
        if found is None or half_kind(found[2]):
            return None
        size = element_bytes(found[2])
        index = element_index(rest, size * 8)
        if index is None or bits < size * 8 or bits % (size * 8):
            return None
        place = array_place(base)
        array, first = place[:place.index("[")], place[place.index("[") + 1:-1]
        text = f"{array}[{first + ' + ' if found[4] else ''}{added(index_text(index)) if found[4] else index_text(index)}]"
        signed = pointers.ELEMENTS[found[2]].startswith("s")
        indexed_values_used.add(found[1])
        if bits == size * 8:
            return text, signed, True
        return cprint.part(bits, text, 0, size * 8, signed), False, True

    def register(self, value):
        """Name of a hardware register at 'value' (NAME_ADDRESS for a variable of the board's plain
        memories), or None."""
        item = self.hardware.get(value)
        if item is not None:
            # (by its number, DEVICE_NUMBERS: its address as the code works places out from it)
            return f"{DEVICE_ADDRESS}({item.name})" if DEVICE_NUMBERS else item.name
        item = self.board.get(value)
        return f"{item.name}_ADDRESS" if item is not None else None

    def device(self, value):
        """Name of the register of a device at 'value' (none of the plain memories'), or None."""
        item = self.hardware.get(value)
        return item.name if item is not None else None

    def device_windows(self):
        """projection.c's lines for DEVICE_PLACES: where each device of the board is on its bus, and how many bytes."""
        lines = [f"/* where each device of the board is on its bus and how many bytes it has, by its number (enum",
                 f"   {DEVICE_PLACE_ENUM}): the only place it is */",
                 f"const uint32_t {DEVICE_WINDOWS}[{DEVICE_PLACE_ENUM.upper()}_COUNT][2] =", "{", "\t{0, 0},"]
        lines += [f"\t{{0x{start:0{ADDRESS_DIGITS}X}u, 0x{size:X}u}},    /* {name} */" for start, size, name in DEVICES]
        return lines + ["};", f"const uint32_t {DEVICE_WINDOWS}_count = {DEVICE_PLACE_ENUM.upper()}_COUNT;", ""]

    def device_table(self):
        """projection.c's lines for DEVICE_NUMBERS: the address of each register of the board, by its number."""
        lines = [f"/* where each register of the board is on its bus, by its number (enum {DEVICE_ENUM}): the only",
                 "   place its address is */",
                 f"const uint32_t {DEVICE_TABLE}[{DEVICE_ENUM.upper()}_COUNT] =", "{", "\t0,"]
        lines += [f"\t0x{address:0{ADDRESS_DIGITS}X}u,    /* {item.name} */"
                  for address, item in sorted(self.hardware.items())]
        return lines + ["};", ""]

    # ---- the header ----

    def declarations(self):
        lines = list(NOTES["variables"])
        if VARIABLES is not None:
            lines.append(f"#define GAME_VARIABLES 0x{VARIABLES:06X}u")
        for address, name in sorted(NAMED_BASES.items()):
            lines.append(f"#define {name} 0x{address:06X}u")
        for address, item in sorted(self.variables.items()):
            lines += self.declare(item, RAM_MACRO, RAM_FUNCTION)
            for (start, bits), overlay in sorted(self.overlays.items()):
                if start == address:
                    lines += self.declare(overlay, RAM_MACRO, RAM_FUNCTION)
        if self.scoped:
            lines += [""] + NOTES["scoped"]
            for family, items in sorted(self.scoped.items()):
                for address, item in sorted(items.items()):
                    lines += self.declare(item, RAM_MACRO, RAM_FUNCTION)
                    for (start, _), overlay in sorted(self.scoped_overlays.get(family, {}).items()):
                        if start == address:
                            lines += self.declare(overlay, RAM_MACRO, RAM_FUNCTION)
        lines += [""] + NOTES["tables"]
        for address, item in sorted(self.tables.items()):
            if address in self.code_tables:
                continue    # (a table of code is C data of function numbers: table.c)
            lines += self.declare(item, ROM_MACRO, ROM_FUNCTION)
        lines += [""] + NOTES["hardware"]
        if DEVICE_NUMBERS:
            # (by number: the address of each is projection.c's, board_register_addresses)
            unnamed = [item.name for item in self.hardware.values() if item.unnamed]
            if unnamed:
                raise SystemExit("DEVICE_NUMBERS: registers of the board with no name in symbols.txt: "
                                 + ", ".join(sorted(unnamed)))
            lines += [f"enum {DEVICE_ENUM}", "{", f"\t{DEVICE_NONE},"]
            lines += [f"\t{item.name}," for _address, item in sorted(self.hardware.items())]
            lines += [f"\t{DEVICE_ENUM.upper()}_COUNT", "};"]
        if DEVICE_PLACES and DEVICES:
            # (the devices by their numbers, a place in one DEVICE_PLACE(DEVICE, offset): where each is, projection.c's)
            lines += ["",
                      "/* the board's devices by their numbers: a place in one is DEVICE_PLACE(DEVICE, offset), read and",
                      "   written through device_read8_at(place)...; where each is on the bus is projection.c's",
                      f"   ({DEVICE_WINDOWS}), the only place it is */",
                      f"enum {DEVICE_PLACE_ENUM}", "{", f"\t{DEVICE_PLACE_NONE},"]
            lines += [f"\t{name}," for _start, _size, name in DEVICES]
            lines += [f"\t{DEVICE_PLACE_ENUM.upper()}_COUNT", "};"]
        for address, item in sorted(self.hardware.items()) if not DEVICE_NUMBERS else ():
            lines.append(f"#define {item.name} 0x{address:0{ADDRESS_DIGITS}X}u")
        if self.board:
            lines += [""] + NOTES.get("board", ["/* the board's plain memories, by name */"])
            for address, item in sorted(self.board.items()):
                lines += self.declare(item, BOARD_MACRO, BOARD_FUNCTION)
        return lines

    @staticmethod
    def declare(item, macro, function):
        if item.host:
            return []    # (in the host's memory: no address, which nothing may reach it by)
        kind = TYPES[item.bits]
        if item.signed:
            kind = kind[1:]
        constness = "const " if macro == ROM_MACRO else ""
        if macro == ROM_MACRO and item.name in pointers.LINK_TABLES:
            pointed = pointers.LINK_TABLES[item.name] + "const *"    # (an array of the loader's pointers)
            cast = f"({pointed}){item.name}_data"
            return [f"#define {item.name}_ADDRESS 0x{item.address:0{ADDRESS_DIGITS}X}u",
                    f"extern const void *{item.name}_data;",
                    f"#define {item.name} " + (f"({cast})" if item.indexed else f"(*{cast})")]
        lines = [f"#define {item.name}_ADDRESS 0x{item.address:0{ADDRESS_DIGITS}X}u"]
        if item.state or item.area is not None:
            return lines    # (a field of the game's state or of an area of the board: state_declaration(), areas())
        if macro == ROM_MACRO and LOADED_TABLES:
            lines.append(f"extern const void *{item.name}_data;")
            if item.indexed:
                lines.append(f"#define {item.name} ((const {kind} *){item.name}_data)")
            else:
                lines.append(f"#define {item.name} (*(const {kind} *){item.name}_data)")
            return lines
        if item.indexed:
            if function == BOARD_FUNCTION and item.bits == 8:
                function = BOARD_BYTE_FUNCTION    # (a byte of the board's memories: at its lane in a 16-bit word)
            lines.append(f"#define {item.name} (({constness}{kind} *){function}({item.name}_ADDRESS))")
        else:
            suffix = "S" if item.signed else ""
            lines.append(f"#define {item.name} {macro}{item.bits}{suffix}({item.name}_ADDRESS)")
        return lines

    def state_declaration(self):
        """C lines for the game's state (STATE): a structure that is the work RAM, its blocks (STATE_BLOCKS)
        and its variables at their places, as the board has them. Names that share bytes (a narrower name
        over a variable's first bytes, a family's own name for a place, a variable inside a block) share a
        union, each at its place in it. An array the code indexes with no count of its own runs as far as
        the next name, or the end of the block it is in."""
        if STATE is None:
            return []
        start, end = WORK_RAM
        blocks = []
        for address, member, struct, count in STATE_BLOCKS:
            if struct is None:
                blocks.append((address, count, f"uint8_t {member}[0x{count:X}];", member))
            else:
                blocks.append((address, pointers.STRUCTS[struct] * count,
                               f"struct {struct} {member}" + (f"[{count}]" if count > 1 else "") + ";", member))
        # (families that give a place the same name and type share one member)
        members = list(blocks) + list(dict.fromkeys(item_members(self.state_items(), blocks, end)))
        names = [member[3] for member in members]
        if len(set(names)) != len(names):
            raise SystemExit("the game's state has two places of one name: " +
                             ", ".join(sorted({name for name in names if names.count(name) > 1})))
        lines = laid_out(STATE, start, end, members)
        lines += [f"_Static_assert(sizeof(struct {STATE}) == 0x{end - start:X}, \"struct {STATE} is {STATE_MEMORY}\");"]
        lines += [f"_Static_assert(offsetof(struct {STATE}, {member}) == 0x{address - start:X}, "
                  f"\"{member} at its place in {STATE_MEMORY}\");" for address, _, _, member in blocks]
        return lines + [f"extern struct {STATE} *{STATE};"] + below_functions()

    def area_declarations(self):
        """C lines for the areas of the board's plain memories (BOARD_AREAS): for each, a structure that is the
        memory, its variables at their places as in state_declaration(), and its pointer. In a memory that keeps
        16-bit words in the host's order (LANE_AREAS) a byte is one of the two of its word, at its lane."""
        lines = []
        for area, (pointer, struct, _storage) in sorted(BOARD_AREAS.items(), key=lambda pair: pair[1][0]):
            start, end = next((start, end) for start, end, name in HARDWARE if name == area)
            items = sorted((item for item in self.board.values() if item.area == pointer),
                           key=lambda item: item.address)
            blocks = []
            for address, member, block_struct, count in BOARD_BLOCKS:
                if hardware_area(address) != area:
                    continue
                if block_struct in pointers.ELEMENTS:
                    # (an array of plain values: of 16 bits in a memory of lanes, which decompile.py checks)
                    size = element_bytes(block_struct)
                    inside = sorted(item.name for item in items if address <= item.address < address + size * count)
                    if inside:
                        raise SystemExit(f"BOARD_BLOCKS: the array {member} has names of symbols.txt inside it: " +
                                         ", ".join(inside))
                    named = sorted((place, name) for place, name in array_names.items()
                                   if address <= place < address + size * count)
                    if named:
                        # (the values symbols.txt names: their numbers, which the C indexes the array by)
                        lines += [f"enum {struct}_{member} {{"] + \
                            [f"\t{name} = 0x{(place - address) // size:X}," for place, name in named] + ["};", ""]
                    ctype = pointers.element_ctype(block_struct, self.layouts.TYPES)
                    blocks.append((address, size * count, f"{ctype} {member}[0x{count:X}];", member))
                    continue
                if area in LANE_AREAS and not (member in BOARD_RECORD_ARRAYS and set(
                        self.layouts.fields.get(block_struct, {}).values()) == {16}):
                    # (a structure's bytes there would each sit at its lane: none yet; one of BOARD_RECORD_ARRAYS all
                    # of whose fields are halfwords is the memory's words, each the field's value on any host)
                    raise SystemExit(f"BOARD_BLOCKS: {member} is in a memory of 16-bit words in the host's order "
                                     f"(LANE_AREAS)")
                blocks.append((address, pointers.STRUCTS[block_struct] * count,
                               f"struct {block_struct} {member}" + (f"[{count}]" if count > 1 else "") + ";", member))
            if area in HALF_AREAS:
                # (a byte for each halfword of address: the arrays of bytes there are all it keeps, each laid out at
                # half its offset, its bytes as many as its values)
                if items:
                    raise SystemExit(f"HALF_AREAS: {', '.join(item.name for item in items)} of {pointer} outside its "
                                     "arrays of bytes (BOARD_BLOCKS)")
                blocks = [(start + (address - start) // 2, size // 2, text, member)
                          for address, size, text, member in blocks]
                end = start + (end - start) // 2
            members = item_members(items, blocks, end)
            if area in LANE_AREAS:
                members = byte_lanes(members, items)
            members = blocks + members
            names = [member[3] for member in members]
            if len(set(names)) != len(names):
                raise SystemExit(f"BOARD_AREAS: the area {pointer} has two places of one name: " +
                                 ", ".join(sorted({name for name in names if names.count(name) > 1})))
            lines += laid_out(struct, start, end, members)
            lines += [f"_Static_assert(sizeof(struct {struct}) == 0x{end - start:X}, "
                      f"\"struct {struct} is the board's memory\");"]
            lines += [f"_Static_assert(offsetof(struct {struct}, {member}) == 0x{address - start:X}, "
                      f"\"{member} at its place in the board's memory\");" for address, _, _, member in blocks]
            lines += [f"extern struct {struct} *{pointer};", ""]
        return lines[:-1]

    def area_definitions(self):
        """C lines that point each area of the board's memories (BOARD_AREAS) at the board's bytes: projection.c's."""
        return [f"struct {struct} *{pointer} = (struct {struct} *){storage};"
                for _area, (pointer, struct, storage) in sorted(BOARD_AREAS.items(), key=lambda pair: pair[1][0])]

    def host_items(self):
        return sorted((item for item in self.state_items() if item.host), key=lambda item: item.address)

    def host_declaration(self):
        """C lines for the game's variables in the host's memory (HOST): their structure, its pointer, and the
        functions that put them into the work RAM at their places (HOST_project) and take them back."""
        if HOST is None:
            return []
        lines = NOTES.get("host", []) + [f"struct {HOST}", "{"]
        for item in self.host_items():
            kind = TYPES[item.bits][1:] if item.signed else TYPES[item.bits]
            lines.append(f"\t{kind} {item.name}" + (f"[0x{item.count:X}]" if item.indexed else "") + ";")
        return lines + ["};", f"extern struct {HOST} *{HOST};", f"void {HOST}_project(void);",
                        f"void {HOST}_unproject(void);",
                        f"void {HOST}_clear(void);"]

    def host_projection(self):
        """C lines of the variables' structure (the runtime's one world: HOST points at it), HOST_clear, which
        clears them with the work RAM, HOST_project and HOST_unproject."""
        if HOST is None:
            return []
        lines = [f"/* the game's variables the C keeps in the host's memory (struct {HOST}), the runtime's one world's */",
                 f"static struct {HOST} first_{HOST};", f"struct {HOST} *{HOST} = &first_{HOST};", "",
                 "/* cleared with the work RAM */", f"void {HOST}_clear(void)", "{",
                 f"\tmemset({HOST}, 0, sizeof *{HOST});", "}", ""]
        comments = {f"{HOST}_project": "/* into the work RAM at their places, where the state's hash and the code that "
                                       "reaches memory by its\n   address read them */",
                    f"{HOST}_unproject": "/* back from the work RAM, after code that reaches memory by its address */"}
        for function, to, source in ((f"{HOST}_project", STATE, HOST), (f"{HOST}_unproject", HOST, STATE)):
            lines += [comments[function], f"void {function}(void)", "{"]
            for item in self.host_items():
                if item.name in CODE_FIELDS:
                    # a code field: the C keeps a function's number, the work RAM the address
                    if to == STATE:
                        lines.append(f"\t{to}->{item.name} = function_address({source}->{item.name});")
                    else:
                        lines.append(f"\t{to}->{item.name} = address_function({source}->{item.name});")
                elif item.indexed:
                    lines += [f"\tfor (size_t index = 0; index < 0x{item.count:X}; index++)",
                              f"\t\t{to}->{item.name}[index] = {source}->{item.name}[index];"]
                else:
                    lines.append(f"\t{to}->{item.name} = {source}->{item.name};")
            lines += ["}", ""]
        return lines[:-1]

    def loaded_tables(self):
        """[(address, name)] of the tables the game loads (LOADED_TABLES): the plain ones and the tables of
        records."""
        if not LOADED_TABLES:
            return []
        found = [(address, item.name) for address, item in self.tables.items() if address not in self.code_tables]
        found += [(address, name) for address, (name, _) in pointers.RECORD_TABLES.items()]
        found += [(address, name) for address, (name, _) in pointers.STATE_RECORDS.items()]
        return sorted(found)


def table_registry(tables, digits, prefix="game"):
    """The C of the table registry (LOADED_TABLES): each table's pointer and what sets it, the table's
    name and its address, which say which piece of the assets it is ('prefix': game_tables, of type
    game_table; sound_tables for the sound program)."""
    lines = [f"const void *{name}_data;" for _, name in tables]
    lines += ["", "/* the tables the game loads from its assets: their names, addresses and pointers */",
              f"const {prefix}_table {prefix}_tables[] =", "{"]
    lines += [f"\t{{ \"{name}\", 0x{address:0{digits}X}u, &{name}_data }}," for address, name in tables]
    lines += ["};", "", f"const size_t {prefix}_table_count = {len(tables)};"]
    links = [name for _, name in tables if name in pointers.LINK_TABLES and name not in BOARD_LINK_TABLES]
    if links:
        lines += ["", "/* those of them that hold links into the program's data, which the loader makes arrays of",
                  "   pointers of (memory.ROM_LINK_TABLES) */",
                  f"const void **const {prefix}_link_tables[] =", "{"]
        lines += [f"\t&{name}_data," for name in links]
        lines += ["};", "", f"const size_t {prefix}_link_table_count = {len(links)};"]
    if pointers.LINK_RECORDS:
        lines += record_kinds(links, tables, prefix)
    if prefix == "game" and BOARD_LINK_TABLES:
        pages = {member: start & 0xFFFF0000 for start, member, _kind, _count in board_arrays()}
        lines += ["", "/* those of them that hold the low halves of the addresses of values of an array of the "
                  "board's areas, which",
                  "   the loader makes arrays of pointers to those values of (memory.BOARD_LINK_TABLES: the page's "
                  "high half) */",
                  f"const game_board_link_table {prefix}_board_link_tables[] =", "{"]
        lines += [f"\t{{ &{name}_data, {board_array_text(BOARD_LINK_TABLES[name], pages[BOARD_LINK_TABLES[name]])} }},"
                  for _, name in tables if name in BOARD_LINK_TABLES]
        lines += ["};", "", f"const size_t {prefix}_board_link_table_count = "
                  f"{sum(name in BOARD_LINK_TABLES for _, name in tables)};"]
    places = [name for _, name in tables if name in DEVICE_FIELDS]
    if prefix == "game" and DEVICE_FIELDS:
        lines += ["", "/* those of them that hold the addresses of the board's devices, which the loader makes arrays of",
                  "   their places of (memory.DEVICE_FIELDS: DEVICE_PLACE, 0 as it is) */",
                  f"const void **const {prefix}_device_tables[] =", "{"]
        lines += [f"\t&{name}_data," for name in places] or ["\tNULL,"]
        lines += ["};", "", f"const size_t {prefix}_device_table_count = {len(places)};"]
    return lines


def board_closing(detail):
    """The rest of a ROM_MEMBER_BOARD row for a member with a closing value (BOARD_LINK_CLOSINGS): no unit, the
    value, and the low halves of the addresses of the array's first and last values; nothing for one without."""
    if len(detail) < 4:
        return ""
    return f", 0u, 0x{detail[3]:04X}u, 0x{detail[4]:04X}u, 0x{detail[5]:04X}u"


def board_address_row(offset, place, detail):
    """The ROM_MEMBER_BOARD row of a 32-bit member that holds the whole address of a value of an array of the board's
    areas (BOARD_LINK_ADDRESSES): 4 bytes, no page, and the addresses of the array's first and last values, which the
    loader holds the member's to (0 is none)."""
    start, _member, kind, count = next(block for block in board_arrays() + (board_record_arrays()
                                       if BOARD_RECORD_ADDRESSES else ()) if block[1] == detail[0])
    last = start + element_bytes(kind) * (count - 1)
    if BOARD_ARRAY_NUMBERS:    # (the array by its number: projection.c's game_board_arrays has its addresses)
        return (f"\t{{ 0x{offset:02X}u, {place}, ROM_MEMBER_BOARD, 4u, 1u, ROM_RECORD_NONE, 0u, 0u, 0u, 0u, "
                f"{board_array_text(detail[0], start)}, 0u }},")
    return (f"\t{{ 0x{offset:02X}u, {place}, ROM_MEMBER_BOARD, 4u, 1u, ROM_RECORD_NONE, 0u, 0u, 0u, 0u, "
            f"0x{start:08X}u, 0x{last:08X}u }},")


def record_kinds(links, tables, prefix):
    """The C of the registry of the record kinds the loader makes native records of (memory.ROM_LINK_RECORDS,
    pointers.LINK_RECORDS): the kind each table of links leads to, a descriptor for each kind (its members: where
    each lies in the V70's record and in the struct, what it is, the kind its link leads to), and the tables of
    records of those kinds."""
    def kind_name(kind):
        return f"ROM_RECORD_{kind}" if kind in pointers.LINK_RECORDS else "ROM_RECORD_NONE"

    lines = ["", "/* the kinds those tables lead to: the loader makes pointers to native records (game_record_kinds)",
             "   where the kind is one, to the pieces' bytes elsewhere (ROM_RECORD_NONE) */" if not STATE_LINK_TABLES else
             "   where the kind is one, to places of the state (ROM_RECORD_STATE, memory.STATE_LINK_TABLES), to the\n"
             "   pieces' bytes elsewhere (ROM_RECORD_NONE) */",
             f"const unsigned {prefix}_link_table_kinds[] =", "{"]
    lines += [f"\t{'ROM_RECORD_STATE' if name in STATE_LINK_TABLES else kind_name(pointers.LINK_TABLE_KINDS.get(name))},"
              for name in links]
    lines += ["};", "",
              "/* the record kinds the loader makes native records of (memory.ROM_LINK_RECORDS): each member's place",
              "   in the record as the V70 holds it and in the struct, what it is (a value, a link, the links after",
              "   the record, the words after it in place), its width and count, and the kind its link leads to */"]
    counts, made = {}, {}
    for kind, members in sorted(pointers.LINK_RECORDS.items(), key=nested_records.inner_first):
        if kind in pointers.LINK_VARIANTS:
            lines += variant_kind(kind, members, kind_name)
            continue
        rows = []
        for name, offset, what, detail, count in members:
            # (a list of functions: one member, the function's number, at the start of a 4-byte element)
            place = f"offsetof(struct {kind}, {name})" if kind not in pointers.ELEMENTS else "0u"
            if what == "function":
                rows.append(f"\t{{ 0x{offset:02X}u, {place}, ROM_MEMBER_FUNCTION, 4u, 1u, ROM_RECORD_NONE }},")
                continue
            if what == "device":
                # (a device's address: the loader puts its place there, DEVICE_FIELDS)
                rows.append(f"\t{{ 0x{offset:02X}u, {place}, ROM_MEMBER_DEVICE, 4u, 1u, ROM_RECORD_NONE }},")
                continue
            if what == "records":
                rows.append(f"\t{{ 0x{offset:02X}u, {place}, ROM_MEMBER_RECORDS_AFTER, 4u, 0u, {kind_name(detail)} }},")
                continue
            if what == "records_in":
                rows += nested_records.rows(kind, name, offset, detail, count, made)    # (NESTED_LINK_RECORDS)
                continue
            if what == "inside":
                rows += [f"\t{{ 0x{at:02X}u, offsetof(struct {kind}, {path}), ROM_MEMBER_VALUE, {bits // 8}u, 1u, "
                         "ROM_RECORD_NONE }," for path, at, bits in detail[1]]
                continue
            if what == "board_jump":
                from . import board_jumps    # (memory.BOARD_JUMP_MEMBERS, step 9 v9f; it imports this module)
                rows.append(board_jumps.row(offset, place, detail))
                continue
            if what == "board" and detail[1] is None:
                rows.append(board_address_row(offset, place, detail))
                continue
            if what == "board":
                # (a link into an array of the board's areas: the loader puts the pointer there, NULL for 0, by the
                # page's high half, BOARD_LINK_MEMBERS)
                rows.append(f"\t{{ 0x{offset:02X}u, {place}, ROM_MEMBER_BOARD, 2u, 1u, ROM_RECORD_NONE, 0u, "
                            f"{board_array_text(detail[0], detail[1])}{board_closing(detail)} }},")
                continue
            if what == "state_byte" and f"{kind}.{name}" in STATE_BYTE_PAGES:
                # (the same, the page as the offset in the state of the variable at its start: STATE_BYTE_PAGES)
                rows.append(f"\t{{ 0x{offset:02X}u, {place}, ROM_MEMBER_STATE_BYTE, 1u, 1u, ROM_RECORD_NONE, 0u, "
                            f"offsetof(struct game, {STATE_BYTE_PAGES[f'{kind}.{name}']}) }},")
                continue
            if what == "state_byte":
                # (the low byte of a value of the state's in a page of the work RAM: the loader puts the pointer there,
                # ram(page | byte), STATE_BYTE_MEMBERS)
                rows.append(f"\t{{ 0x{offset:02X}u, {place}, ROM_MEMBER_STATE_LINK, 1u, 1u, ROM_RECORD_NONE, 0u, "
                            f"0x{detail[1]:08X}u }},")
                continue
            if what == "values":
                continue    # (the values closed by 0 after the record: the kind's 'closed', CLOSED_RECORDS)
            if what == "bits":
                # (one of the values a byte holds: its bits from detail[1] up, detail[2] kept; TEXT_CELL_CALLS' attributes)
                rows.append(f"\t{{ 0x{offset:02X}u, {place}, ROM_MEMBER_BITS, 1u, 1u, ROM_RECORD_NONE, 0u, 0u, "
                            f"{detail[1]}u, 0x{detail[2]:X}u }},")
                continue
            if what == "cell":
                from . import cell_records    # (a cell's character or colour, memory.CELL_RECORDS, step 9 t9e)
                rows.append(cell_records.row(kind, name, offset, place))
                continue
            if what == "next":
                # (the record after it in its stream, which the loader makes: CLOSED_RECORD_NEXTS)
                rows.append(f"\t{{ 0x{offset:02X}u, {place}, ROM_MEMBER_NEXT, 4u, 1u, {kind_name(detail)} }},")
                continue
            if what == "step":
                # (a number of bytes of an array's values: the loader puts the number of values there,
                # BOARD_STEP_MEMBERS)
                rows.append(f"\t{{ 0x{offset:02X}u, {place}, ROM_MEMBER_BOARD_STEP, 4u, 1u, ROM_RECORD_NONE, 0u, 0u, "
                            f"{detail[1]}u }},")
                continue
            if what in ("closed", "word", "top", "object", "self"):
                rows.append(f"\t{{ 0x{offset:02X}u, {place}, {special_member(members, what, detail, kind_name)}"
                            f"{object_place(kind, offset) if what == 'object' else ''} }},")
                continue
            if what == "link" and count == 0:
                rows.append(f"\t{{ 0x{offset:02X}u, {place}, ROM_MEMBER_LINKS_AFTER, 4u, 0u, {kind_name(detail)} }},")
                number = pointers.LINK_MIXED.get((kind, name))
                if number is not None:
                    rows.append(f"\t{{ 0x{offset:02X}u, offsetof(struct {kind}, {number}), ROM_MEMBER_WORDS_AFTER, 4u, 0u, "
                                "ROM_RECORD_NONE },")
                continue
            if what == "link" and (kind, name) in pointers.LINK_STATE:
                rows.append(f"\t{{ 0x{offset:02X}u, {place}, ROM_MEMBER_STATE_LINK, 4u, 1u, ROM_RECORD_NONE }},")
                continue
            if what == "link":
                rows.append(f"\t{{ 0x{offset:02X}u, {place}, ROM_MEMBER_LINK, 4u, {count or 1}u, {kind_name(detail)} }},")
                if count is None and (kind, name) in pointers.LINK_MIXED:
                    rows.append(f"\t{{ 0x{offset:02X}u, offsetof(struct {kind}, {pointers.LINK_MIXED[(kind, name)]}), "
                                "ROM_MEMBER_VALUE, 4u, 1u, ROM_RECORD_NONE },")
                continue
            rows.append(f"\t{{ 0x{offset:02X}u, {place}, ROM_MEMBER_VALUE, {detail[0] // 8}u, {count or 1}u, ROM_RECORD_NONE }},")
        lines += [f"static const rom_record_member {kind}_members[] =", "{"] + rows + ["};", ""]
        counts[kind] = len(rows)
        made[kind] = rows
    lines += [f"const rom_record_kind {prefix}_record_kinds[ROM_RECORD_COUNT] =", "{"]
    for kind in sorted(pointers.LINK_RECORDS):
        count = counts.get(kind)
        host_size = f"sizeof(struct {kind})" if kind not in pointers.ELEMENTS \
            else f"sizeof({pointers.element_ctype(kind, pointers.Layouts.TYPES)})"
        size = pointers.STRUCTS[kind]
        cases = ", NULL" if pointers.LINK_VARIANTS else ""    # (the cases of a kind of records of several sizes)
        if kind in pointers.LINK_VARIANTS:
            size, count = pointers.LINK_VARIANTS[kind].size, len(pointers.LINK_VARIANTS[kind].head)
            cases = f", &{kind}_variants"
        closed = next((detail for _n, _o, what, detail, _c in pointers.LINK_RECORDS[kind] if what == "values"), None)
        if closed is not None:
            # (records of values closed by 0, laid out one after another: the values' width, CLOSED_RECORDS)
            cases = f"{cases or ', NULL'}, {closed // 8}u"
        lines.append(f"\t[ROM_RECORD_{kind}] = {{ \"{kind}\", 0x{size:X}u, {host_size}, "
                     f"{kind}_members, {count}u{cases} }},")
    lines += ["};", "", f"const size_t {prefix}_record_kind_count = ROM_RECORD_COUNT;"]
    records = [(name, struct) for _address, (name, struct) in sorted(pointers.RECORD_TABLES.items())
               if struct in pointers.LINK_RECORDS and any(name == other for _a, other in tables)]
    lines += ["", "/* the tables of records of those kinds (table NAME KIND): the loader sets their pointers to the",
              "   native records */"]
    if records:
        lines += [f"const game_record_table {prefix}_record_tables[] =", "{"]
        lines += [f"\t{{ &{name}_data, ROM_RECORD_{struct} }}," for name, struct in records]
        lines += ["};"]
    else:
        lines.append(f"const game_record_table {prefix}_record_tables[1] = {{ {{ NULL, ROM_RECORD_NONE }} }};")
    lines += ["", f"const size_t {prefix}_record_table_count = {len(records)};"]
    return lines


def object_place(kind, offset):
    """What the descriptor of the link an object takes also says: its place in struct object (ROM_OBJECT_PLACES)."""
    return f", offsetof(struct object, {pointers.OBJECT_LINK_PLACES[(kind, offset)]})" if ROM_OBJECT_PLACES else ""


def special_member(members, what, detail, kind_name):
    """What record_kinds()'s C says of a member of one of the kinds of its own: what it is, its width, its count and
    its kind (of the link an object takes, where the record's function lies)."""
    if what == "object":
        function = next(offset for _name, offset, other, _detail, _count in members if other == "function")
        return f"ROM_MEMBER_OBJECT_LINK, 4u, 1u, 0x{function:02X}u"
    if what == "top":
        return "ROM_MEMBER_TOP_BYTE, 4u, 1u, ROM_RECORD_NONE"
    if what == "self":
        return f"ROM_MEMBER_LINK_SELF, 2u, 1u, {kind_name(detail)}"
    if what == "word":
        return f"ROM_MEMBER_LINK_24, 4u, 1u, {kind_name(detail)}"
    return f"ROM_MEMBER_LINKS_CLOSED, 4u, 0u, {kind_name(detail)}"


def variant_kind(kind, members, kind_name):
    """record_kinds()'s C for a kind of records of several sizes (pointers.LINK_VARIANTS): the members every record
    has, those of each case, and the cases, each with the numbers that pick it and what follows its records."""
    records = pointers.LINK_VARIANTS[kind]
    described = {offset: (what, detail, count) for _name, offset, what, detail, count in members if what != "object"}
    objects = {offset: name for name, offset, what, _detail, _count in members if what == "object"}

    def rows(found):
        lines = []
        for member in found:
            if member.place in objects:
                # (the link an object takes from the member, beside its number or in its place)
                function = next(other.offset for other in found if described.get(other.place, ("",))[0] == "function")
                lines.append(f"\t{{ 0x{member.offset:02X}u, offsetof(struct {kind}, {objects[member.place]}), "
                             f"ROM_MEMBER_OBJECT_LINK, 4u, 1u, 0x{function:02X}u{object_place(kind, member.place)} }},")
            if member.place not in described:
                continue
            what, detail, count = described[member.place]
            width = 4 if what != "value" else detail[0] // 8
            lines.append(f"\t{{ 0x{member.offset:02X}u, offsetof(struct {kind}, {member.name}), "
                         f"ROM_MEMBER_{what.upper()}, {width}u, {count or 1}u, "
                         f"{kind_name(detail) if what == 'link' else 'ROM_RECORD_NONE'} }},")
        return lines
    lines = [f"static const rom_record_member {kind}_members[] =", "{"] + rows(records.head) + ["};", ""]
    cases = []
    for case, variant in records.cases.items():
        own = rows([member for member in records.members[case] if member.name != "next"])
        if own:
            lines += [f"static const rom_record_member {kind}_{case}_members[] =", "{"] + own + ["};", ""]
        follows = "ROM_NEXT_NONE, 0u" if variant.end else \
            f"ROM_NEXT_LINK, 0x{records.jumps[case]:02X}u" if case in records.jumps else \
            f"ROM_NEXT_CASE, {list(records.cases).index(records.after[case])}u" if case in records.after else \
            "ROM_NEXT_RECORD, 0u"
        low, high = (variant.low, variant.high) if variant.after is None else (1, 0)    # (no number picks it)
        cases.append(f"\t{{ {low}, {high}, 0x{variant.size:X}u, {follows}, "
                     + (f"{kind}_{case}_members, {len(own)}u }},    /* {case} */" if own else f"NULL, 0u }},    /* {case} */"))
    selector = records.selector
    lines += [f"static const rom_record_case {kind}_cases[] =", "{"] + cases + ["};", "",
              f"static const rom_record_variants {kind}_variants =", "{",
              f"\t0x{selector.offset:02X}u, {selector.bits // 8}u, {int(selector.kind[0] == 's')}, "
              f"offsetof(struct {kind}, next), {kind}_cases, {len(cases)}u", "};", ""]
    return lines


def index_limit(rest):
    """The largest index 'rest' can be: a byte's when it is one (on a map that says so), else a halfword's."""
    while BYTE_INDEXES and isinstance(rest, ir.Op) and rest.name in ("zext", "fits"):
        if rest.args[0].bits <= 8:
            return 0xFF
        rest = rest.args[0]
    return 0xFFFF


BYTE_INDEXES = False    # whether index_limit() looks at the index (the V60's program never needed it)
# whether an index or an offset that is written after a + goes in parentheses when an operator of it binds less than
# the + does: without them the C of 64 + (x & 3) is 64 + x & 3, which is (64 + x) & 3
ADDED_IN_PARENTHESES = False
# the operators that bind less than + (a & that starts the text takes an address, and -> is another operator)
BINDS_LESS = {"<<", ">>", "<", "<=", ">", ">=", "==", "!=", "&", "^", "|", "&&", "||", "?", ":", ","}
C_TOKEN = re.compile(r"\w+|->|<<|>>|<=|>=|==|!=|&&|\|\||\S")


def added(text):
    """The text of a value to write after a + (ADDED_IN_PARENTHESES)."""
    if not ADDED_IN_PARENTHESES:
        return text
    depth = 0
    for number, token in enumerate(C_TOKEN.findall(text)):
        if token in ("(", "["):
            depth += 1
        elif token in (")", "]"):
            depth -= 1
        elif depth == 0 and number and token in BINDS_LESS:
            return f"({text})"
    return text


def accesses_of(functions):
    """(address expression, bits) of every memory read and write of the functions."""
    found = []
    for function in functions:
        for block in function.blocks.values():
            for statement in block.statements + [block.end]:
                if isinstance(statement, ir.Store):
                    found.append((statement.address, statement.bits))
                for expression in ir.statement_expressions(statement):
                    for node in ir.walk(expression):
                        if isinstance(node, ir.Load):
                            found.append((node.address, node.bits))
    return found

# register -> (address, {function: register}): a register the program shares that every write gives the same address,
# but in the functions named, which keep a value of their own in it, in the other register: no global of the C
# (register_constants.py; leave the register out of signatures.CONTEXT). Empty: none
REGISTER_ADDRESSES = {}
# registers that start at 0 and whose writes keep the high half 0: a halfword write is a write of the whole register
# (register_constants.py; leave them out of signatures.CONTEXT). Empty: none
REGISTER_ZERO_HIGH = frozenset()

# {register: name}: the base name of the variables a register's values become once it is no global any more
REGISTER_NAMES = {}

# CODE_ACCESSORS' members hold the function's number alone. The C's setters tell the runtime where (STRUCT_MEMBER_written:
# game/support.h), which puts the original's address into the frame's image; table.c lists the data's 32-bit code
# fields (game_code_fields) for the loader to turn into numbers, and has a table of functions for each list of
# offsets from a function (NAME_handlers)
CODE_STATE = False
# CODE_STATE: in the state's natural layout the numbers have members of their own, and the bytes they had
# (MEMBER_bytes) stay for what else is kept there; the setters clear them
CODE_STATE_APART = False
# CODE_STATE: the "struct.member" entries that also get a setter for a handler the data gives as an offset from a
# function (STRUCT_set_MEMBER_from_offset), which tells the runtime of the offset the C keeps too
CODE_STATE_OFFSET_SETTERS = frozenset()
