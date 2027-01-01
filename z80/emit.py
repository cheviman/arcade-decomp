# license:BSD-3-Clause
# copyright-holders:Sebastian Toyos
"""
Name:        emit.py
Description: writes the sound program's functions as C, through the decompiler's writer
Version:     0.1.0
Created:     13-10-2026
Modified:    01-01-2027
Author:      Sebastian Toyos

The decompiler's FunctionWriter does the work (decompiler/emit.py); this gives it the Z80's memory and
effects. MEMORY_MAP is the Z80's for decompiler/memory.py and decompiler/pointers.py: the RAM it shares
with the main CPU (E000-FFFF) holds the variables and the structures sound_symbols.txt names, read and
written as lvalues over those bytes (SOUND_RAM8, VOICE(p)->field); the program ROM (0000-9FFF) the tables;
the banked page of the sound ROM (A000-BFFF) and the sound chip (C000-DFFF) are the board's, reached through
its bus by name (game_profile.SOUND_HARDWARE). Another board gives its own map in the profile: SOUND_RAM_AREA and
SOUND_ROM_AREA (TMNT: the Z80's own RAM at 8000-87FF, its program at 0000-7FFF, the chips at 9000-F000). A computed address no structure explains goes over the bus, z80_read8/16() and z80_write8/16()
(runtime/include/sound/support.h). The timing model's Effects (z80_block, z80_cycles), DI and EI, OUT and
the block moves print as calls of that header, the ports by the names sound_symbols.txt gives them.
"""
from decompiler import cprint
from decompiler import cpu
from decompiler import emit
from decompiler import memory
from decompiler import pointers
from decompiler import state_arrays
from v60 import ir
from z80 import byte_walks
from z80 import events
from z80 import host_links
from z80 import own_state
from z80 import queues
from z80 import rom_moves

SHARED_RAM = (0xE000, 0x10000)
PROGRAM_ROM = (0x0000, 0xA000)
TIMED = True            # (decompile_sound.TIMED: without its time, the refresh register is a random number's)
PLAYED = False          # the C as the game plays it, with no chip, no bus and no time of the board's in it: what it reads at
                        # a computed address is the program's data (decompile_sound.without_chips)
BLOCK_FETCHES = True    # a block's z80_block() says its opcode fetches too, which count R up (the game's runtime
                        # keeps R: game_profile.SOUND_BLOCK_FETCHES)
NUMBER_ARGUMENTS = {}   # {function name: registers} whose constants are numbers (game_profile.SOUND_NUMBER_ARGUMENTS)
SPLIT_STORES = False    # a store of a constant over several named fields as one assignment each, as the main CPU's C
                        # writes it (game_profile.SOUND_JOIN_CONSTANT_STORES, whose joined bytes may be two fields)


def use_memory_map(names, arrays):
    """Makes the Z80's memory the one decompiler/memory.py and decompiler/pointers.py work on: 'names'
    (disassemble.Names) gives the structures, 'arrays' ({struct: (first, count)}) where they stand one
    after another."""
    import game_profile
    from decompiler import memory
    from decompiler import pointers
    global BLOCK_FETCHES, SHARED_RAM, PROGRAM_ROM, NUMBER_ARGUMENTS, SPLIT_STORES
    BLOCK_FETCHES = getattr(game_profile, "SOUND_BLOCK_FETCHES", True)
    NUMBER_ARGUMENTS = dict(getattr(game_profile, "SOUND_NUMBER_ARGUMENTS", {}))
    SPLIT_STORES = getattr(game_profile, "SOUND_JOIN_CONSTANT_STORES", False)
    SHARED_RAM = getattr(game_profile, "SOUND_RAM_AREA", SHARED_RAM)
    PROGRAM_ROM = getattr(game_profile, "SOUND_ROM_AREA", PROGRAM_ROM)
    memory.WORK_RAM = SHARED_RAM
    memory.ROM_AREAS = (PROGRAM_ROM,)
    memory.ADDRESS_MASK = 0xFFFF
    memory.ADDRESS_DIGITS = 4
    memory.RAM_MACRO, memory.ROM_MACRO = "SOUND_RAM", "SOUND_ROM"
    memory.RAM_FUNCTION, memory.ROM_FUNCTION = "sound_ram_at", "sound_data_at"
    memory.LOADED_TABLES = getattr(game_profile, "SOUND_LOADED_TABLES", False)
    memory.COUNTED_FROM_ONE = getattr(game_profile, "SOUND_COUNTED_FROM_ONE", False)
    memory.NAMES_BEFORE_TABLES = getattr(game_profile, "SOUND_NAMES_BEFORE_TABLES", 0)
    memory.UNBOUNDED_READS = getattr(game_profile, "SOUND_TABLE_REGISTERS", False)
    memory.PAGED = False
    memory.PLAYER_FIELDS = None
    memory.CANONICAL = lambda address: address
    memory.ROM_NAMES_FROM = 0x0100    # the restarts and the interrupt's code are below
    memory.VARIABLES = None
    memory.HARDWARE = list(game_profile.SOUND_HARDWARE)    # the board's: its banked window and its sound chip
    memory.BUS_ONLY = []
    memory.BYTE_INDEXES = True
    memory.NAMED_BASES = {}
    # the RAM it shares with the V70 as its state, one structure the C reaches through a pointer of the profile's
    # name (game_profile.SOUND_STATE: sound->voice_modulation), its arrays of structures the structure's blocks
    # (sound->voices[n]); None: each variable a macro over its address (SOUND_RAM8(NAME_ADDRESS))
    memory.STATE = getattr(game_profile, "SOUND_STATE", None)
    memory.STATE_MEMORY = "the RAM it shares"
    # its pointers that walk the state's records across calls (game_profile.SOUND_WALK_HANDED: the voice a call hands
    # back), and by a register that holds a record's size (SOUND_WALK_HELD: add hl,de)
    memory.STATE_WALK_HANDED = getattr(game_profile, "SOUND_WALK_HANDED", False)
    memory.STATE_WALK_HELD = getattr(game_profile, "SOUND_WALK_HELD", False)
    # and the sequence players, one per page, as pointers that walk them within a page and onto the next
    # (SOUND_PAGED_WALKS: ld l,n; inc l; dec l; inc h)
    memory.STATE_PAGED_WALKS = getattr(game_profile, "SOUND_PAGED_WALKS", False)
    # ... and moved by a number of pages worked out (SOUND_PAGE_STEPS: add a,h; ld h,a)
    memory.STATE_PAGE_STEPS = getattr(game_profile, "SOUND_PAGE_STEPS", False)
    # ... and any pointer moved by a register that holds a whole number of its records (SOUND_HELD_MOVES: add ix,de)
    memory.STATE_HELD_MOVES = getattr(game_profile, "SOUND_HELD_MOVES", False)
    # ... and its parameters that type each other in a cycle (SOUND_PARAM_CYCLES: start_sound, take_sound_command)
    memory.STATE_PARAM_CYCLES = getattr(game_profile, "SOUND_PARAM_CYCLES", False)
    # ... and its fills as fill_block calls (SOUND_FILLS)
    memory.STATE_FILLS = getattr(game_profile, "SOUND_FILLS", False)
    # ... and its slots that keep a pointer's page (SOUND_PAGE_SLOTS)
    memory.STATE_PAGE_SLOTS = getattr(game_profile, "SOUND_PAGE_SLOTS", False)
    # ... and its variables that hold a record's address as pointers in a host part (SOUND_HOST_LINKS: next_voice)
    memory.STATE_HOST_LINKS = frozenset(getattr(game_profile, "SOUND_HOST_LINKS", ()))
    # ... and those that hold an address past their record's start (SOUND_HOST_LINK_OFFSETS: drum_timeout_cursor)
    memory.STATE_HOST_LINK_OFFSETS = getattr(game_profile, "SOUND_HOST_LINK_OFFSETS", False)
    # ... and those that hold a place of a table of its data (SOUND_HOST_ROM_LINKS: engine_sweep_position)
    memory.STATE_HOST_ROM_LINKS = getattr(game_profile, "SOUND_HOST_ROM_LINKS", False)
    # ... and the fields of its records that hold a place of its data (SOUND_HOST_FIELD_LINKS: the sequence players')
    memory.STATE_HOST_FIELD_LINKS = dict(getattr(game_profile, "SOUND_HOST_FIELD_LINKS", {}))
    # ... and the links its data holds that those functions read (SOUND_DATA_LINKS: start_sequence's and
    # playlist_command's)
    memory.STATE_DATA_LINKS = dict(getattr(game_profile, "SOUND_DATA_LINKS", {}))
    # ... and its LDIRs from its ROM's data into the state as copies (SOUND_ROM_MOVES: copy_from_data)
    memory.STATE_ROM_MOVES = getattr(game_profile, "SOUND_ROM_MOVES", False)
    # ... and its walks of bytes over an array of 16-bit values as byte offsets into it (SOUND_BYTE_WALKS:
    # set_halfword_byte, z80/byte_walks.py)
    memory.STATE_BYTE_WALKS = getattr(game_profile, "SOUND_BYTE_WALKS", False)
    # ... and its results only, typed by their handback lines (SOUND_RESULT_HANDBACKS: load_fm_patch's patch_data)
    memory.RESULT_HANDBACKS = getattr(game_profile, "SOUND_RESULT_HANDBACKS", False)
    # ... and its switches on an address read out of a jump table on the index instead (SOUND_INDEX_SWITCHES:
    # playlist_command's command, its table read by read_table_word in its place, z80/links.inline_reads)
    memory.INDEX_SWITCHES = getattr(game_profile, "SOUND_INDEX_SWITCHES", False)
    # ... and its arrays of values it keeps typed pointers into (SOUND_VALUE_ARRAYS: member -> elements kind)
    memory.STATE_VALUE_ARRAYS = dict(getattr(game_profile, "SOUND_VALUE_ARRAYS", {}))
    # its stack slots that keep a pointer to a record of the state's (SOUND_STATE_SLOTS: (function, kind), the voice
    # PUSH HL keeps across a loop's body)
    memory.STATE_SLOTS = frozenset(getattr(game_profile, "SOUND_STATE_SLOTS", ()))
    pointers.SLOTS = memory.STATE_SLOTS
    # and its temporaries that are pointers to the state's records (SOUND_TEMPS: (function, kind), ex de,hl's)
    memory.ROM_TEMPS = frozenset(getattr(game_profile, "SOUND_TEMPS", ()))
    # and its parameters that come in past their record's start (SOUND_ENTRY_OFFSETS: the voice at its chip_channel),
    # on with the walks they take that from (STATE_WALK_RECORDS)
    memory.STATE_ENTRY_OFFSETS = memory.STATE_WALK_RECORDS = getattr(game_profile, "SOUND_ENTRY_OFFSETS", False)
    # its tables of 16-bit links as arrays of pointers (SOUND_LINK_TABLES: z80/links.py)
    memory.ROM_LINK_TABLES = frozenset(getattr(game_profile, "SOUND_LINK_TABLES", ()))
    memory.STATE_BLOCKS = tuple(sorted((first, f"{struct}s", struct, count) for struct, (first, count) in arrays.items())) \
        if memory.STATE is not None else ()
    memory.NOTES = dict(game_profile.SOUND_NOTES)
    pointers.STRUCTS = dict(names.structs)
    pointers.PLAYERS = (0, 0, 0)
    pointers.VARIABLES = None
    pointers.CONTEXT_KINDS = {}
    pointers.OBJECT_REGISTERS = ()
    pointers.HANDLER_FIELD = None
    pointers.WORK_RAM = SHARED_RAM
    pointers.ADDRESS_MASK = 0xFFFF
    pointers.POINTER_BITS = 16
    pointers.PAGE_LINKS = False
    pointers.ROM_DATA = (0x0100, PROGRAM_ROM[1])
    pointers.ARRAYS = dict(arrays)
    pointers.INSTANCES = {}
    pointers.VARIABLE_BLOCKS = {}
    pointers.BASE_KINDS = {}
    pointers.PAGE_LINK_KINDS = {}
    pointers.NESTED = {}
    pointers.BELOW = {}
    pointers.OWN_REGISTERS = ()
    pointers.STRUCT_FUNCTION = "sound_ram_at"
    pointers.ROM_STRUCTS = set(names.rom_structs)    # records of the sound program's ROM: read only
    pointers.RUNS = set(names.rom_structs)           # ... one after another wherever a pointer starts
    pointers.ELEMENTS = dict(names.arrays)           # its values a pointer walks ("elements" lines)
    pointers.UNALIGNED = set(names.unaligned or ())  # ... at addresses not a multiple of their width
    pointers.RECORD_TABLES = dict(names.record_tables)    # its tables of records, by name
    pointers.FIELD_ARRAYS = {key: (int(names.fields[key][1][1:]), count) for key, count in names.field_arrays.items()}
    # ... and the records of another kind that follow a record of it, its flexible member (memory.STATE_RECORD_ARRAYS:
    # an instrument's key splits after its flags, instrument->splits[n]): none without it
    pointers.RECORD_ARRAYS = record_arrays(names) if memory.STATE_RECORD_ARRAYS else {}
    pointers.RECORD_ARRAY_READS = bool(memory.STATE_RECORD_ARRAYS)
    pointers.ROM_FUNCTION = "sound_data_at"
    pointers.CONSTANTS = True
    pointers.PAGED = True    # the sequence players, one per page from E900
    pointers.PAGE_MOVES = memory.STATE_PAGED_WALKS
    pointers.PAGE_STEPS = memory.STATE_PAGE_STEPS
    host_links.configure(names, arrays)
    # the records of the arrays (array lines) are structures at a fixed address too, whose fields the code reaches by
    # their own address (the profile's SOUND_INSTANCES, off by default: each such address a variable of its own,
    # unk_8301), and the records that have a name of their own (SOUND_NAMED_BASES: CHANNEL(SPEECH_CHANNEL)->sound
    # rather than CHANNEL(CHANNEL_ADDRESS(12))->sound)
    pointers.INSTANCES = {first + number * names.structs[struct]: (struct, names.structs[struct])
                          for struct, (first, count) in arrays.items() for number in range(count)} \
        if getattr(game_profile, "SOUND_INSTANCES", False) else {}
    memory.NAMED_BASES = dict(getattr(game_profile, "SOUND_NAMED_BASES", {}))
    # the structure a family of the program's functions names its own way (scoped lines), and the register its
    # handlers find theirs in, kept on the stack across a call too (PUSH IX ... POP IX): the profile's
    # SOUND_FAMILY_STRUCT and SOUND_OBJECT_REGISTER, none by default (no families)
    family = getattr(game_profile, "SOUND_FAMILY_STRUCT", None)
    if family is not None:
        registers = {name: index for index, name in cpu.current.register_names.items()}
        emit.FAMILY_STRUCT = family
        emit.OWN_OBJECT = (registers[game_profile.SOUND_OBJECT_REGISTER],)
        emit.OWN_THROUGH_STACK = True
    # (the profile's SOUND_NESTED_FAMILIES, off by default: a family whose name starts with another's takes its fields)
    pointers.NESTED_FAMILIES = getattr(game_profile, "SOUND_NESTED_FAMILIES", False)
    # (the profile's SOUND_INSTANCE_FAMILIES, none by default: the family a record at a fixed address is in, in the
    # functions whose names start so, {(address, prefix): family}, as the 68000's INSTANCE_FAMILIES_BY_FUNCTION: The
    # Simpsons' sound_main sets up the K053260's records, whose chip bytes are the pcm family's)
    emit.INSTANCE_FAMILIES_BY_FUNCTION = dict(getattr(game_profile, "SOUND_INSTANCE_FAMILIES", {}))
    # the names the 68000's C takes from what the code does (decompiler/emit.py), for the sound program's: the
    # profile's SOUND_PARAMS_BY_USE, SOUND_NAMES_BY_STORES, SOUND_PARAMS_FROM_CALLERS and SOUND_NAMES_BY_COMPARISONS,
    # off by default
    emit.PARAMS_BY_USE = getattr(game_profile, "SOUND_PARAMS_BY_USE", False)
    emit.NAMES_BY_STORES = getattr(game_profile, "SOUND_NAMES_BY_STORES", False)
    emit.PARAMS_FROM_CALLERS = getattr(game_profile, "SOUND_PARAMS_FROM_CALLERS", False)
    emit.NAMES_BY_COMPARISONS = getattr(game_profile, "SOUND_NAMES_BY_COMPARISONS", False)
    # (the profile's SOUND_NAMES_PAST_STORES, off by default: a value only stored as it is, besides passed on, takes the
    # name of the calls it is passed to)
    emit.NAMES_PAST_STORES = getattr(game_profile, "SOUND_NAMES_PAST_STORES", False)
    # (the profile's SOUND_NARROW_RESULTS, off by default: a result of 8 or 16 bits goes on through the caller's pointer too)
    emit.NARROW_RESULTS = getattr(game_profile, "SOUND_NARROW_RESULTS", False)
    # (the profile's SOUND_REGISTER_NAMES_KEPT, off by default: no local takes the name of a register, which a parameter may have)
    emit.REGISTER_NAMES_KEPT = getattr(game_profile, "SOUND_REGISTER_NAMES_KEPT", False)


def record_arrays(names):
    """pointers.RECORD_ARRAYS from sound_symbols.txt's 'field STRUCT OFFSET NAME STRUCT2[]' lines: (struct, offset) ->
    (name, records), the records the C reads through the record's flexible member. Stops the decompile where there
    are none, and at a record a table holds whole (C has no array of records with a flexible member)."""
    found = {key: (names.record_array_names[key], records) for key, records in names.record_arrays.items()}
    if not found:
        raise SystemExit("SOUND_RECORD_ARRAYS: sound_symbols.txt has no records that follow a record "
                         "('field STRUCT OFFSET NAME STRUCT2[]')")
    for table, struct in sorted(names.record_tables.values()):
        if any(outer == struct for outer, _offset in found):
            raise SystemExit(f"SOUND_RECORD_ARRAYS: the table {table} holds {struct} whole, and records follow {struct}: "
                             "C has no array of records with a flexible member")
    return found


def page_step_pairs(names, arrays):
    """{function name: {pair}}: the pairs a param line types as a pointer to a paged record (a structure a page
    long whose array starts on a page: the sequence players), which z80/pairs.py leaves whole so that the C pointer
    moves by pages as one value (the profile's SOUND_PAGE_STEPS, memory.STATE_PAGE_STEPS); {} without it."""
    import game_profile
    if not getattr(game_profile, "SOUND_PAGE_STEPS", False):
        return {}
    found = {}
    for (function, register), struct in names.param_structs.items():
        if names.structs.get(struct) == 0x100 and struct in arrays and arrays[struct][0] & 0xFF == 0:
            found.setdefault(function, set()).add(register)
    return found


def repeats_byte(source, destination, count, upward):
    """Whether a block's move is LDIR from a place to the next: the byte at the first over the ones after it"""
    return all(isinstance(arg, ir.Const) for arg in (source, destination, count, upward)) and upward.value == 1 \
        and destination.value == source.value + 1 and count.value


class SoundNames(emit.Names):
    def memory(self, load):
        host_links.reached(self.writer, load)
        found = queues.place(self.writer, load)    # (a MIDI queue's byte: memory.STATE_QUEUE_PAIRS)
        if found is not None:
            return found
        found = super().memory(load)
        if found is not None:
            return found
        if PLAYED:
            # a port of the program's (sound_symbols.txt's event_port lines), or a computed address: the program's data
            if isinstance(load.address, ir.Const) and load.address.value in events.PORTS:
                return f"{events.PORTS[load.address.value]}()", False
            if not self.writer.of_the_runtime:
                return f"SOUND_ROM{load.bits}({self.writer.address(load.address)})", False
        device = self.writer.named_device(load.address)
        if device is not None:
            return f"{memory.DEVICE_READ}{load.bits}({device})", False    # (a register by its number: DEVICE_NUMBERS)
        # a computed address: over the board's bus
        return f"z80_read{load.bits}({self.writer.address(load.address)})", False


def fits8(node):
    """True if 'node' holds no more than 8 bits: a byte, a value cut or widened from one, a small number."""
    if isinstance(node, ir.Const):
        return node.value <= 0xFF
    if isinstance(node, ir.Op) and node.name in ("zext", "fits"):
        return getattr(node.args[0], "bits", 16) <= 8
    return getattr(node, "bits", 16) <= 8


class SoundPrinter(emit.Printer):
    def __init__(self, writer):
        super().__init__(writer)
        self.names = SoundNames(writer)
        self.addressing = False    # printing the address of a memory access (SoundWriter.address)

    def emit(self, node):
        found = queues.compared(self.writer, node)    # (a MIDI queue compared with one: memory.STATE_QUEUE_PAIRS)
        if found is not None:
            return cprint.Value(found, cprint.EQUALITY, True, "int")
        tested = host_links.low_byte_test(self.writer, node)
        if tested is None:
            tested = host_links.bank_end_test(self.writer, node)    # (memory.STATE_BANK_WRAPS)
        return tested if tested is not None else super().emit(node)

    def bitwise(self, node):
        name, args, bits = node.name, node.args, node.bits
        if name == "or" and bits == 16:
            for keep, low in (args, args[::-1]):
                if isinstance(keep, ir.Op) and keep.name == "and" and keep.args[1] == ir.Const(0xFF00, 16) \
                        and fits8(low) and (self.addressing or self.names.pointer(keep.args[0])):
                    # a pointer moved to another place of its 256-byte page (the MIDI queue's next byte,
                    # a field of the page's sequence player): IN_PAGE(pointer, low) in sound/support.h
                    return cprint.Value(f"IN_PAGE({self.any(keep.args[0]).text}, {self.any(low).text})",
                                        cprint.PRIMARY, True, "int")
        return super().bitwise(node)


def same_value(first, second, statements, at):
    """True when 'first' and 'second' hold the same value at statements[at]: the same node, or a stack slot the
    block set from the other with nothing setting either between."""
    if first == second:
        return True
    for slot, other in ((first, second), (second, first)):
        if not isinstance(slot, ir.Stack):
            continue
        for back in range(at - 1, -1, -1):
            statement = statements[back]
            if isinstance(statement, ir.SetStack) and statement.offset == slot.offset:
                return statement.value == other and isinstance(other, (ir.Reg, ir.Const))
            if isinstance(other, ir.Reg) and isinstance(statement, ir.SetReg) and statement.index == other.index:
                return False
            if isinstance(statement, (ir.Call, ir.Effect)):
                return False
    return False


class SoundWriter(emit.FunctionWriter):
    def __init__(self, *args, **kwargs):
        super().__init__(*args, **kwargs)
        self.printer = SoundPrinter(self)
        self.fills = {}         # id of a fill's move_block -> its fill_block (memory.STATE_FILLS)
        self.filled = set()     # ids of the stores those fills start with
        self.fill_links = {}    # id of a fill's move_block -> the lines after it for the links it clears (host_links)
        # (a function the runtime has its own of keeps what it does to the board as it is: decompile_sound.py)
        self.of_the_runtime = self.emitter.names.get(self.function.entry) in self.emitter.replaced

    def numbers(self):
        """The decompiler's numbers, and with the profile's SOUND_NUMBER_ARGUMENTS ({function name: registers}, none
        by default) the constants a block sets those registers to before it calls (or jumps to) that function: a
        pitch is a number whatever data of the program ROM is at that address (The Simpsons' set_pitch)."""
        found = super().numbers()
        arguments = NUMBER_ARGUMENTS
        if not arguments or getattr(self, "_argument_numbers", False):
            return found
        self._argument_numbers = True
        registers = {name: index for index, name in cpu.current.register_names.items()}
        wanted = {}
        for entry, name in self.emitter.names.items():
            if name in arguments:
                wanted[entry] = {registers[register] for register in arguments[name]}
        for block in self.function.blocks.values():
            statements = block.statements + [block.end]
            for position, statement in enumerate(statements):
                target = statement.target if isinstance(statement, (ir.Call, ir.TailCall)) else None
                if target is None or target not in wanted:
                    continue
                left = set(wanted[target])
                for earlier in reversed(statements[:position]):
                    if isinstance(earlier, ir.SetReg) and earlier.index in left:
                        left.discard(earlier.index)
                        value = earlier.value
                        while isinstance(value, ir.Op) and value.name in ("zext", "sext", "trunc", "fits"):
                            value = value.args[0]
                        if isinstance(value, ir.Const):
                            found.add(id(value))
                    if not left:
                        break
        return found

    def written_statements(self, node):
        statements = super().written_statements(node)
        if memory.STATE_FILLS:
            for at in range(1, len(statements)):
                fill = self.fill(statements, at)
                if fill is not None:
                    self.fills[id(statements[at])] = fill
                    self.filled.add(id(statements[at - 1]))
                    self.fill_links[id(statements[at])] = host_links.cleared(statements[at - 1], statements[at]) \
                        + host_links.fields_cleared(self, statements[at - 1], statements[at])
        if memory.STATE_VALUE_ARRAYS:
            state_arrays.inline_counts(self, statements)    # (a number of its values kept in a register)
            state_arrays.pair_stores(self, statements)    # (one of its values stored a byte at a time)
        return statements

    def chosen_temp(self, temp):
        """An event's argument kept to the call (events.outline): event_ and the argument's name."""
        name = events.argument_of(temp)
        if name is None:
            return super().chosen_temp(temp)
        taken, count = set(self.temps.values()), 1
        while (found := f"event_{name}" + (f"_{count}" if count > 1 else "")) in taken:
            count += 1
        return found

    def fill(self, statements, at):
        """The fill_block for statements[at - 1:at + 1] when they are a fill: a store of a byte, then a move_block that
        starts at it and writes up from the byte after, of a constant count; or None."""
        store, move = statements[at - 1], statements[at]
        if not isinstance(store, ir.Store) or store.bits != 8 \
                or not (isinstance(move, ir.Effect) and move.name == "move_block"):
            return None
        source, destination, count, upward = move.args
        if not isinstance(count, ir.Const) or not count.value or upward != ir.Const(1, 1) \
                or not same_value(source, store.address, statements, at):
            return None
        if isinstance(source, ir.Const):
            if destination != ir.Const(source.value + 1, source.bits):
                return None
        elif not (isinstance(destination, ir.Op) and destination.name == "add"
                  and destination.args[1] == ir.Const(1, destination.bits)
                  and same_value(destination.args[0], source, statements, at)):
            return None
        length = count.value + 1
        text = self.typed_fill_text(source, length, self.stored(store.value, 8))
        if text is not None:
            self.emitter.fills_used.append(self.function.name)
            slot = destination.args[0] if isinstance(destination, ir.Op) else None
            if isinstance(slot, ir.Stack):
                # (the slot that only held the start for the move: PUSH HL, POP DE in clear_player)
                kept = [statement for statement in statements[:at] if isinstance(statement, ir.SetStack)
                        and statement.offset == slot.offset]
                read = any(isinstance(node, ir.Stack) and node.offset == slot.offset
                           for block in self.function.blocks.values() for statement in block.statements
                           if statement is not move
                           for expression in ir.statement_expressions(statement) for node in ir.walk(expression))
                if kept and not read:
                    self.filled.add(id(kept[-1]))
        return text

    def place_at(self, source, offset):
        """The node of 'source' moved on by 'offset' bytes."""
        if isinstance(source, ir.Const):
            return ir.Const((source.value + offset) & 0xFFFF, source.bits)
        return ir.Op("add", (source, ir.Const(offset, source.bits)), source.bits) if offset else source

    def typed_fill_text(self, source, length, value):
        """fill_block of 'length' bytes from 'source' with 'value', as what it covers (or None)."""
        own = memory.STATE_OWN    # (the records cleared, not their bytes: z80/own_state.py)
        if own and value not in ("0", "0u"):
            raise SystemExit(f"SOUND_OWN_STATE: {self.function.name}: a fill with {value}")
        whole = self.typed_lvalue(source, length)
        if whole is not None:
            place, kind, is_array = whole
            if own:
                if is_array or kind[0] != "struct":
                    raise SystemExit(f"SOUND_OWN_STATE: {self.function.name}: a fill of {place}")
                return own_state.record_fill(self.emitter.layouts, kind[1], place, length)
            return f"fill_block({place if is_array else '&' + place}, {value}, sizeof {place});"
        records = sorted({size for size in pointers.STRUCTS.values() if size}, reverse=True)
        for size in records:
            # whole elements of an array
            if length % size or length == size:
                continue
            first, last = self.typed_lvalue(source, size), self.typed_lvalue(self.place_at(source, length - size), size)
            if first is None or last is None or first[1] != last[1] or first[1][0] != "struct":
                continue
            head, _, index = first[0].rpartition("[")
            tail, _, end = last[0].rpartition("[")
            if not head or head != tail or not index.endswith("]") or not end.endswith("]"):
                continue
            try:
                if int(end[:-1], 0) - int(index[:-1], 0) + 1 != length // size:
                    continue
            except ValueError:
                continue
            if own:
                return own_state.records_fill(first[1][1], head, index[:-1], length // size)
            return f"fill_block(&{first[0]}, {value}, {length // size}u * sizeof {first[0]});"
        for size in records:
            # a record's bytes from its start through a member
            if size <= length:
                continue
            record = self.typed_lvalue(source, size)
            if record is None or record[1][0] != "struct":
                continue
            if own:
                return own_state.record_fill(self.emitter.layouts, record[1][1], record[0], length)
            pointer, prefix = (record[0][1:], record[0][1:] + "->") if record[0].startswith("*") \
                else ("&" + record[0], record[0] + ".")
            for width in (1, 2):
                member = self.typed_lvalue(self.place_at(source, length - width), width)
                if member is not None and member[0].startswith(prefix):
                    path = member[0][len(prefix):]
                    return f"fill_block({pointer}, {value}, offsetof(struct {record[1][1]}, {path}) + sizeof {member[0]});"
            # (bytes past its last member too: clear_player's 31, through playlist_high and 15 the program never uses)
            return f"fill_block({pointer}, {value}, 0x{length:X}u);"
        if isinstance(source, ir.Const) and memory.STATE is not None and source.value == memory.WORK_RAM[0] \
                and length < memory.WORK_RAM[1] - memory.WORK_RAM[0]:
            # the state's bytes from its start
            if own:
                return own_state.state_fill(source.value + length)
            return f"fill_block({memory.STATE}, {value}, 0x{length:X}u);"
        return None

    def statement(self, statement):
        if id(statement) in self.filled:
            return []
        if id(statement) in self.fills:
            fill = self.fills[id(statement)]
            if isinstance(fill, list):
                return fill    # (the records themselves, their links with them: z80/own_state.py)
            return [fill] + self.fill_links.get(id(statement), [])    # (state_arrays.pair_stores: none)
        walked = byte_walks.statement(self, statement)    # (a byte offset into halfwords: memory.STATE_BYTE_WALKS)
        if walked is not None:
            return walked
        linked = host_links.store(self, statement)
        if linked is not None:
            return linked
        if isinstance(statement, ir.Store):
            target = self.memory(statement.address, statement.bits, id(statement))
            if target is not None and target[2]:
                if SPLIT_STORES:
                    # (a constant over two named fields, one assignment each: count = 0x2A, timer = 0x20; any other part
                    # of a field is written as the part it is)
                    split = self.split_store(statement) if target[0].startswith(("AS", "AT")) \
                        or self.family_splits(statement) else None
                    return split if split is not None else [self.assignment(target[0], statement, target[1])]
                assigned = self.assignment(target[0], statement, target[1])
                if assigned.startswith(("AS", "AT")):
                    # (no name covers what it writes: the fields it writes bytes of, each by its name, as the
                    # V60's writer does)
                    composed = self.composed_store(statement)
                    if composed is not None:
                        return composed
                return [assigned]
            if target is not None:
                raise emit.EmitError(f"{self.function.name}: writes the program ROM")
            if PLAYED and isinstance(statement.address, ir.Const) and statement.address.value in events.PORTS:
                return [f"{events.PORTS[statement.address.value]}({self.stored(statement.value, statement.bits)});"]
            device = self.named_device(statement.address)
            if device is not None:
                # (a register by its number: DEVICE_NUMBERS)
                return [f"{memory.DEVICE_WRITE}{statement.bits}({device}, {self.stored(statement.value, statement.bits)});"]
            return [f"z80_write{statement.bits}({self.address(statement.address)}, {self.stored(statement.value, statement.bits)});"]
        return super().statement(statement)

    def copied_sources(self, statement):
        return rom_moves.sources(self, statement)

    def rom_link_kind(self, value, state, wanted, kinds=None):
        kind = super().rom_link_kind(value, state, wanted, kinds)
        if kind is None and host_links.FIELDS:
            kind = host_links.element_step(self, value, wanted)    # (a field link's pointer stepped: position--)
        if kind is None and memory.STATE_DATA_LINKS:
            kind = host_links.data_link_kind(self, value)    # (a link the data holds: sound_data_link(...))
        return kind

    def pointer_locals(self, with_params=False):
        kinds = super().pointer_locals(with_params)
        if host_links.FIELDS:
            kinds.update(host_links.param_kinds(self, kinds))    # (a parameter that only steps along the data)
        return kinds

    def slot_kind(self, offset):
        if offset in self.slot_kinds:
            return self.slot_kinds[offset]
        kind = super().slot_kind(offset)
        if kind is None and host_links.FIELDS:
            self.slot_kinds[offset] = None    # (none while the closure it asks asks again)
            kind = host_links.slot_kind(self, offset)    # (a pointer into the data a field link holds, kept: PUSH HL)
            self.slot_kinds[offset] = kind
        return kind

    def walk_steps(self, name, struct, typed_parameter=False):
        steps = super().walk_steps(name, struct, typed_parameter)
        if steps is None and host_links.FIELDS and struct in host_links.field_kinds():
            return {}    # (a pointer into the program's data a field link holds: it moves as a C pointer does)
        return steps

    def link_element(self, node):
        found = host_links.field_load(self, node)    # (a field of a record that links into the data)
        return found if found is not None else super().link_element(node)

    def pointer_value(self, value, struct, shift=0):
        linked = host_links.load(self, value, struct, shift)
        return linked if linked is not None else super().pointer_value(value, struct, shift)

    def address(self, node):
        """C for the address of a memory access over the bus (a pointer: SoundPrinter.bitwise)."""
        self.printer.addressing = True
        try:
            return self.exact(node)
        finally:
            self.printer.addressing = False

    def port(self, node):
        name = self.emitter.ports.get(node.value) if isinstance(node, ir.Const) else None
        return name or self.exact(node)

    def effect(self, statement):
        name = statement.name
        args = statement.args
        if name == "z80_block":
            if not BLOCK_FETCHES:
                return [f"z80_block({args[0].value});"]
            return [f"z80_block({args[0].value}, {args[1].value});"]
        if name == "refresh_read" and not TIMED:
            return [f"{self.register_set(args[1].value)} = sound_random();"]
        if name == "refresh_read":
            return [f"{self.register_set(args[1].value)} = refresh_read({args[0].value});"]
        if name == "z80_cycles":
            return [f"z80_cycles({args[0].value});"]
        if name == "z80_halt":
            return ["z80_halt();"]
        if name == "interrupts_off":
            return ["interrupts_off();"]
        if name == "interrupts_on":
            # EI as a block's last instruction: the interrupt waits for the block after the next start
            return ["interrupts_on_after_block();" if args[0].value else "interrupts_on();"]
        if name == "port_out":
            return [f"port_out({self.port(args[0])}, {self.exact(args[1])});"]
        if name == events.NAME:
            return [events.text(args, [self.exact(arg) for arg in args[1:]])]
        if name == "move_block":
            host_links.moved(self, statement)
            copied = rom_moves.text(self, statement)    # (from the ROM's data: memory.STATE_ROM_MOVES)
            if copied is not None:
                return [copied]
            if PLAYED and not self.of_the_runtime and repeats_byte(*args):
                return [f"repeat_byte({self.exact(args[0])}, {self.exact(args[2])});"]
            source, destination, count, upward = (self.exact(arg) for arg in args)
            return [f"move_block({source}, {destination}, {count}, {upward});"]
        raise emit.EmitError(f"{self.function.name}: effect {name}")


class SoundEmitter(emit.Emitter):
    """emit.Emitter with nothing of the V60 program's: no context registers; the sound program's
    structures (pointers.Layouts) and ports."""

    def __init__(self, functions, signatures, names, memory_, always, layouts, ports, context=()):
        # (context: the registers the whole program keeps, global variables; none by default)
        super().__init__(functions, signatures, names, tuple(context), set(), memory_, always, lambda address: 0)
        self.layouts = layouts
        self.ports = dict(ports)
        self.saved_locals = True
        self.reroll = True    # copy_sample_page's 256 LDI in a row
        self.fills_used = []    # functions with a fill as a fill_block (memory.STATE_FILLS)
        self.host_links_used = set()    # (link, "read" or "store"), (kind, "test"): memory.STATE_HOST_LINKS
        self.rom_moves_used = 0    # the moves from the ROM's data written as copy_from_data (memory.STATE_ROM_MOVES)
        self.flow = None

    def restores_current(self, entry):
        return None, None

    def port_declarations(self):
        return [f"#define {name} 0x{port:02X}u" for port, name in sorted(self.ports.items())]
