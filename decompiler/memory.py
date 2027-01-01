"""
Name:        memory.py
Description: the game's variables, tables and hardware registers by name: work RAM variables as C
             lvalues laid over the original RAM, program ROM tables as arrays, the board's registers as
             named addresses
Version:     0.1.0
Created:     12-10-2026
Modified:    29-12-2026
Author:      Sebastian Toyos

Work RAM (0x200000-0x20FFFF) stays the board's byte array, so the state compares byte for byte with the
reference. A variable is a macro for a typed lvalue at its address (game/support.h: RAM8, RAM16, RAM32):
"frames_to_wait = 1;", "unk_20E5A2 &= 0x7Fu;". One the code reads with an index ("[R0]") is an array:
"unk_20E590[r0]". The program ROM's data is read the same way through rom(): "rom_10B6CC[r1]". The
board's registers keep going through the bus (reading or writing them does things), by name:
"mem_write8(IO_PORT_D, r2)".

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
from collections import Counter

from v60 import ir

from . import cprint
from . import pointers

WORK_RAM = (0, 0)
# other stretches where the program keeps variables of its own, as it does in the work RAM (the spare part of a video
# chip's RAM): [(first address, end)]
SPARE_RAM = ()
ROM_AREAS = ((0x000000, 0x200000), (0xF00000, 0x1000000))    # the program ROM, the first area holding it whole
ADDRESS_MASK = 0xFFFFFF
ADDRESS_DIGITS = 6
RAM_MACRO, ROM_MACRO = "RAM", "ROM"          # the lvalue and rvalue macros (game/support.h) ...
RAM_FUNCTION, ROM_FUNCTION = "ram", "rom"    # ... and what gives a pointer into either
BOARD_MACRO, BOARD_FUNCTION = "BOARD", "board"    # ... and into the board's plain memories (PLAIN_HARDWARE)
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
# how an element of an array of work RAM (or of the board's plain memories) is written: None for NAME[index], or a
# function (name, index text, bits) -> C (the 68000's: the work RAM the board keeps the other way round, whose
# arrays are macros of the element's place, NAME(index): m68000/emit.py)
RAM_ELEMENT = None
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
HARDWARE = [(0x300000, 0x320000, "VIDEO"), (0x400000, 0x420000, "SPRITE_RAM"), (0x500000, 0x500010, "SPRITE_CONTROL"),
            (0x600000, 0x610000, "PALETTE"), (0x610000, 0x620000, "MIXER"), (0x700000, 0x702000, "SOUND"),
            (0xC00000, 0xC00080, "IO"), (0xD00000, 0xD00010, "IRQ"), (0xD80000, 0xD80010, "RANDOM")]


def work_ram(address):
    return WORK_RAM[0] <= address < WORK_RAM[1] or any(start <= address < end for start, end in SPARE_RAM)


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


class Item:
    def __init__(self, address, name, bits, signed=False):
        self.address = address
        self.name = name
        self.bits = bits
        self.signed = signed
        self.indexed = False
        self.count = None     # an array's number of elements (symbols.txt: var NAME[COUNT])


class Memory:
    def __init__(self, names, accesses, data_names=None, own=None):
        """'names': disassemble.Names; 'accesses': (address expression, bits) of every read and write;
        'data_names': {address: name} of the data labels symbols.txt has (tables of code addresses), which
        name the tables that start there; 'own': {family: accesses} of the reads and writes a family of
        functions makes of work RAM it names its own way (scoped global): an indexed one makes the family's
        variable an array, and leaves alone the variable the rest of the program knows there."""
        self.variables = {}
        self.tables = {}
        self.hardware = {}
        # where a list walk starts: a structure there would have the list's head as one of its fields
        self.anchors = dict(getattr(names, "anchors", {}))
        self.overlays = {}    # (address, bits) -> Item: a narrower name for a variable's first bytes
        self.scoped = {}      # family -> {address: Item}: work RAM a family of functions uses its own way
        self.scoped_overlays = {}    # family -> {(address, bits): Item}: a narrower name for its first bytes
        self.nested = {}    # what family_items works out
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
                # (table NAME[COUNT]: an element read by its own address is that element, NAME[n])
                self.tables[address].count = count
                self.tables[address].indexed = True
        for address, (name, kind) in names.hardware.items():
            self.hardware[address] = Item(address, name, SIGNED[kind][0])

        widths = {"variables": {}, "tables": {}, "hardware": {}}
        indexed = set()
        board_indexed = set()
        # the tables of records (pointers.py reads them by name and field): no plain table of their own; loaded a
        # record at a time (the 68000's RECORD_TABLES), all their records ("table NAME[COUNT] STRUCT"), else the first
        counts = getattr(names, "counts", {}) if pointers.RECORDS_LOADED_WHOLE else {}
        records = [(address, address + names.structs[struct] * counts.get(address, 1))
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
            widths[where].setdefault(value, Counter())[bits] += 1
            if parts is not None:
                indexed.add(value)
        self.add_unnamed(self.variables, widths["variables"], lambda address: f"unk_{address:0{ADDRESS_DIGITS}X}")
        data_names = data_names or {}
        self.add_unnamed(self.tables, widths["tables"],
                         lambda address: data_names.get(address, f"rom_{address:0{ADDRESS_DIGITS}X}"))
        self.add_unnamed(self.hardware, widths["hardware"],
                         lambda address: f"{hardware_area(address)}_{address:0{ADDRESS_DIGITS}X}")
        # the board's plain memories: variables of the board, not registers
        self.board = {address: self.hardware.pop(address) for address in list(self.hardware)
                      if plain_hardware(address)}
        for address in board_indexed & set(self.board):
            self.board[address].indexed = True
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

    def family_items(self, family, overlays=False):
        """{address: Item} of the work RAM a family names its own way ({(address, bits): Item} with 'overlays'). With
        NESTED_FAMILIES, those of the families its name starts with too, where it has none of its own there
        (stage_7_scene_lift is of stage_7_scene)"""
        table = self.scoped_overlays if overlays else self.scoped
        if not NESTED_FAMILIES or not family:
            return table.get(family, {})
        found = self.nested.get((family, overlays))
        if found is None:
            found = dict(table.get(family, {}))
            own = [(item.address, item.address + item.bits // 8) for item in self.scoped.get(family, {}).values()]
            for other in sorted((name for name in self.scoped if family.startswith(name + "_")), key=len, reverse=True):
                items = self.scoped[other].values()
                for key, item in table.get(other, {}).items():
                    if all(item.address >= end or item.address + item.bits // 8 <= start for start, end in own):
                        found.setdefault(key, item)
                own += [(item.address, item.address + item.bits // 8) for item in items]
            self.nested[(family, overlays)] = found
        return found

    def add_unnamed(self, items, widths, name_of):
        for address, counts in sorted(widths.items()):
            if address in items or self.inside(items, address) is not None or self.element(items, address):
                continue
            bits = max(counts, key=lambda width: (counts[width], -width))
            following = items.get(address + bits // 8)
            if COUNTED_FROM_ONE and following is not None and following.bits == bits and items is self.tables:
                following.indexed = True
                continue    # (the table after it, read from an index that starts at 1: access() names it)
            if UNBOUNDED_READS and LOADED_TABLES and items is self.tables and self.table_after(address) is not None:
                continue    # (the base of a table the code indexes from before its start: named_read() names it)
            items[address] = Item(address, name_of(address), bits)

    def table_after(self, address):
        """(table, how many bytes before it 'address' is) for an address of the program ROM no more than
        NAMES_BEFORE_TABLES bytes before a table, in no table itself; or None."""
        if not NAMES_BEFORE_TABLES or address in self.tables or self.inside(self.tables, address) is not None                 or self.element(self.tables, address) is not None:
            return None
        for distance in range(1, NAMES_BEFORE_TABLES + 1):
            item = self.tables.get(address + distance)
            if item is not None:
                return item, distance
        return None

    @staticmethod
    def element(items, address):
        """(array, element number, byte into it) when 'address' falls in an array symbols.txt gives the number
        of elements of (var NAME[COUNT]), past its first element's start; or None."""
        for item in items.values():
            if item.count is not None and item.address < address < item.address + item.count * (item.bits // 8):
                return (item,) + divmod(address - item.address, item.bits // 8)
        return None

    @staticmethod
    def inside(items, address):
        """An item that 'address' falls inside of (not at its start), or None."""
        for start in range(address - 1, address - 4, -1):
            item = items.get(start)
            if item is not None and not item.indexed and start + item.bits // 8 > address:
                return item
        return None

    # ---- what the printer asks ----

    def indexed_text(self, items, item, index):
        """C for the element 'index' (its C) of the array 'item' of 'items': NAME[index], or what RAM_ELEMENT
        makes of an array of work RAM or of the board's plain memories"""
        if RAM_ELEMENT is not None and items is not self.tables:
            return RAM_ELEMENT(item.name, index, item.bits)
        return f"{item.name}[{index}]"

    def scalar(self, items, address, bits):
        item = items.get(address)
        if item is not None:
            name = self.indexed_text(items, item, "0") if item.indexed else item.name
            overlay = self.overlays.get((address, bits)) if items is self.variables else None
            if item.bits != bits and overlay is not None:
                return overlay.name
            return name if item.bits == bits else cprint.part(bits, name, 0, item.bits)
        outer = self.inside(items, address)
        if outer is not None:
            return cprint.part(bits, outer.name, address - outer.address, outer.bits)
        found = self.element(items, address)
        if found is not None:
            array, number, byte = found
            name = self.indexed_text(items, array, str(number))
            return name if byte == 0 and bits == array.bits else cprint.part(bits, name, byte, array.bits)
        return None

    def access(self, address, bits, index_text, indexed=False):
        """C for an access of 'bits' at 'address' (an IR expression): (text, signed, is RAM) or None. The
        text is an lvalue for work RAM and an rvalue for the ROM. 'index_text' prints an index. With
        'indexed', what is added to the constant is an index whatever its size (a pointer to a variable
        moved by it: no pointer of its own)."""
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
        # (or a sign-extended word into the work RAM, "(A5,D7.w)" with the array's address in A5: the element that
        # many on, or before it, as the RAM macro reads it by the address, SIGNED_INDEXES)
        signed_index = SIGNED_INDEXES and work_ram(base) and isinstance(rest, ir.Op) and rest.name == "sext" \
            and isinstance(rest.args[1], ir.Const) and rest.args[1].value <= 16
        if not indexed and not signed_index and not table_index(rest, bits):
            return self.named_read(own_copy(base), rest, bits, index, index_text)
        ram = work_ram(base)
        board = plain_hardware(base) and base in self.board
        reach = index_limit(rest) * (bits // 8)
        if BOUNDED_INDEXES:
            reach = min(reach, offset_bound(rest))
        if not ram and not board and (not program_rom(base) or base + reach >= ROM_AREAS[0][1]):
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
            return f"RAM{bits}(GAME_VARIABLES + {index_text(rest)})", False, True
        if base not in items:
            found = self.element(items, base)
            following = items.get(base + bits // 8)
            if found is None and following is not None and following.bits == bits and index is not None:
                # one element before an array, where the code counts from 1 (car_numbers[players_left - 1])
                before = ir.op("sub", (index, ir.Const(1, index.bits)), index.bits)
                return self.indexed_text(items, following, index_text(before)), following.signed, lvalue
            if found is None:
                return None if lvalue else self.named_read(base, rest, bits, index, index_text)
            # an index from an element of an array past its first (the scrolls of the second tile layer)
            array, number, byte = found
            if byte == 0 and index is not None and array.bits == bits:
                return self.indexed_text(items, array, f"{number} + {index_text(index)}"), array.signed, lvalue
            narrow = element_index(rest, array.bits) if byte == 0 and array.bits < bits and lvalue else None
            if narrow is not None:
                # several elements at once, as the original's one wider access (AS32(video_registers[32 +
                # index * 2u]): two halfword registers cleared together)
                return cprint.part(bits, self.indexed_text(items, array, f"{number} + {index_text(narrow)}"), 0,
                                   array.bits), False, lvalue
            if LOADED_TABLES and not lvalue:
                return f"TABLE{bits}({array.name}, 0x{base - array.address:X}u + {index_text(rest)})", False, False
            macro = (ram_macro if lvalue else ROM_MACRO) + str(bits)
            return f"{macro}({array.name}_ADDRESS + 0x{base - array.address:X}u + {index_text(rest)})", False, lvalue
        item = items[base]
        if base == VARIABLES:
            macro = (ram_macro if lvalue else ROM_MACRO) + str(bits)
            return f"{macro}(GAME_VARIABLES + {index_text(rest)})", False, lvalue
        if index is not None and item.bits == bits and item.indexed:
            # (an index on from a variable that is no array is the bytes after it, below: its element would not be C)
            return self.indexed_text(items, item, index_text(index)), item.signed, lvalue
        if LOADED_TABLES and not lvalue:
            # a loaded table read at another width than its elements': by its name and the offset in bytes
            return f"TABLE{bits}({item.name}, {index_text(rest)})", False, False
        macro = (ram_macro if lvalue else ROM_MACRO) + str(bits)
        start = "GAME_VARIABLES" if base == VARIABLES else f"{item.name}_ADDRESS"
        return f"{macro}({start} + {index_text(rest)})", False, lvalue

    def named_read(self, base, rest, bits, index, index_text):
        """C for a read of a loaded table at 'base' plus 'rest' that access() finds no element for (UNBOUNDED_READS):
        an index the analysis cannot bound, a few bytes into a table, or from a few bytes before one (NAMES_BEFORE_
        TABLES): by the table's name and the bytes into it, or its element where the widths agree; else None."""
        if not UNBOUNDED_READS or not LOADED_TABLES or not program_rom(base) or base < ROM_NAMES_FROM:
            return None
        item = self.tables.get(base)
        if item is not None:
            return f"TABLE{bits}({item.name}, {index_text(rest)})", False, False
        for start in range(base - 1, base - 4, -1):
            outer = self.tables.get(start)
            if outer is not None and start + outer.bits // 8 > base:
                # (a byte into an element: the high byte of pcm_effect_handlers' entry)
                return f"TABLE{bits}({outer.name}, 0x{base - start:X}u + {index_text(rest)})", False, False
        after = self.table_after(base)
        if after is None:
            return None
        item, distance = after
        size = bits // 8
        if item.indexed and item.bits == bits and index is not None and distance % size == 0:
            # (a table the code counts from past its start: pcm_note_pitches[pitch - 0xCu])
            before = ir.op("sub", (index, ir.Const(distance // size, index.bits)), index.bits)
            return self.indexed_text(self.tables, item, index_text(before)), item.signed, False
        before = ir.op("sub", (rest, ir.Const(distance, rest.bits)), rest.bits)
        return f"TABLE{bits}({item.name}, {index_text(before)})", False, False

    def register(self, value):
        """Name of a hardware register at 'value' (NAME_ADDRESS for a variable of the board's plain
        memories), or None."""
        item = self.hardware.get(value)
        if item is not None:
            return item.name
        item = self.board.get(value)
        return f"{item.name}_ADDRESS" if item is not None else None

    def device(self, value):
        """Name of the register of a device at 'value' (none of the plain memories'), or None."""
        item = self.hardware.get(value)
        return item.name if item is not None else None

    # ---- the header ----

    def declarations(self, work_ram_too=True):
        """The declarations; without the work RAM's variables where the C has them as a structure (open_ram.py)"""
        lines = list(NOTES["variables"]) if work_ram_too else []
        if VARIABLES is not None:
            lines.append(f"#define GAME_VARIABLES 0x{VARIABLES:06X}u")
        for address, name in sorted(NAMED_BASES.items()):
            lines.append(f"#define {name} 0x{address:0{ADDRESS_DIGITS}X}u")
        for address, item in sorted(self.variables.items()) if work_ram_too else ():
            lines += self.declare(item, RAM_MACRO, RAM_FUNCTION)
            for (start, bits), overlay in sorted(self.overlays.items()):
                if start == address:
                    lines += self.declare(overlay, RAM_MACRO, RAM_FUNCTION)
        if self.scoped and work_ram_too:
            lines += [""] + NOTES["scoped"]
            for family, items in sorted(self.scoped.items()):
                for address, item in sorted(items.items()):
                    lines += self.declare(item, RAM_MACRO, RAM_FUNCTION)
                    for (start, _), overlay in sorted(self.scoped_overlays.get(family, {}).items()):
                        if start == address:
                            lines += self.declare(overlay, RAM_MACRO, RAM_FUNCTION)
        lines += [""] + NOTES["tables"]
        for address, item in sorted(self.tables.items()):
            lines += self.declare(item, ROM_MACRO, ROM_FUNCTION)
        lines += [""] + NOTES["hardware"]
        for address, item in sorted(self.hardware.items()):
            lines.append(f"#define {item.name} 0x{address:0{ADDRESS_DIGITS}X}u")
        if self.board:
            lines += [""] + NOTES.get("board", ["/* the board's plain memories, by name */"])
            for address, item in sorted(self.board.items()):
                lines += self.declare(item, BOARD_MACRO, BOARD_FUNCTION)
        return lines

    @staticmethod
    def declare(item, macro, function):
        kind = TYPES[item.bits]
        if item.signed:
            kind = kind[1:]
        constness = "const " if macro == ROM_MACRO else ""
        lines = [f"#define {item.name}_ADDRESS 0x{item.address:0{ADDRESS_DIGITS}X}u"]
        if macro == ROM_MACRO and LOADED_TABLES:
            lines.append(f"extern const void *{item.name}_data;")
            if item.indexed:
                lines.append(f"#define {item.name} ((const {kind} *){item.name}_data)")
            else:
                lines.append(f"#define {item.name} (*(const {kind} *){item.name}_data)")
            return lines
        if item.indexed and RAM_ELEMENT is not None and macro != ROM_MACRO:
            suffix = "S" if item.signed else ""
            step = f" * {item.bits // 8}u" if item.bits > 8 else ""
            lines.append(f"#define {item.name}(index) {macro}{item.bits}{suffix}({item.name}_ADDRESS + (index){step})")
        elif item.indexed:
            lines.append(f"#define {item.name} (({constness}{kind} *){function}({item.name}_ADDRESS))")
        else:
            suffix = "S" if item.signed else ""
            lines.append(f"#define {item.name} {macro}{item.bits}{suffix}({item.name}_ADDRESS)")
        return lines

    def loaded_tables(self):
        """[(address, name)] of the tables the game loads (LOADED_TABLES): the plain ones and the tables of
        records."""
        if not LOADED_TABLES:
            return []
        found = [(address, item.name) for address, item in self.tables.items()]
        found += [(address, name) for address, (name, _) in pointers.RECORD_TABLES.items()]
        return sorted(found)


def table_registry(tables, digits, prefix="game", widths=None):
    """The C of the table registry (LOADED_TABLES): each table's pointer and what sets it, the table's
    name and its address, which say which piece of the assets it is ('prefix': game_tables, of type
    game_table; sound_tables for the sound program). 'widths' ({name: bytes}): the size of each one's values too,
    for a loader that has to turn them to the computer's order."""
    lines = [f"const void *{name}_data;" for _, name in tables]
    lines += ["", "/* the tables the game loads from its assets: their names, addresses and pointers */",
              f"const {prefix}_table {prefix}_tables[] =", "{"]
    lines += [f"\t{{ \"{name}\", 0x{address:0{digits}X}u, &{name}_data{f', {widths[name]}' if widths else ''} }},"
              for address, name in tables]
    lines += ["};", "", f"const size_t {prefix}_table_count = {len(tables)};"]
    return lines


def index_limit(rest):
    """The largest index 'rest' can be: a byte's when it is one (on a map that says so), else a halfword's."""
    while BYTE_INDEXES and isinstance(rest, ir.Op) and rest.name in ("zext", "fits"):
        if rest.args[0].bits <= 8:
            return 0xFF
        rest = rest.args[0]
    return 0xFFFF


BYTE_INDEXES = False    # whether index_limit() looks at the index (the V60's program never needed it)
# whether a table's reach is also bounded by the masks and shifts of the offset the code adds ((x & 3) << 2 reaches
# 12 bytes past the table's start, whatever x's width): the 68000's (m68000/emit.py)
BOUNDED_INDEXES = False
# whether an array of the work RAM read with a sign-extended word ("(A5,D7.w)") reads its element by that number,
# whatever the number's range: the 68000's, with the profile's SIGNED_OFFSETS (m68000/emit.py)
SIGNED_INDEXES = False


def offset_bound(node):
    """The largest value the offset 'node' can have, from its masks, shifts, constant factors and widths"""
    if isinstance(node, ir.Const):
        return node.value
    whole = (1 << node.bits) - 1 if node.bits <= 64 else 1 << 64
    if not isinstance(node, ir.Op):
        return whole
    name, args = node.name, node.args
    if name == "and":
        return min(offset_bound(arg) for arg in args)
    if name in ("zext", "fits"):
        return min(whole, offset_bound(args[0]))
    if name == "trunc":
        return min(whole, offset_bound(args[0]))
    if name == "shl" and isinstance(args[1], ir.Const):
        return min(whole, offset_bound(args[0]) << args[1].value)
    if name == "shr" and isinstance(args[1], ir.Const):
        return offset_bound(args[0]) >> args[1].value
    if name == "mul" and isinstance(args[1], ir.Const):
        return min(whole, offset_bound(args[0]) * args[1].value)
    if name in ("add", "or"):
        return min(whole, sum(offset_bound(arg) for arg in args))
    return whole
# whether a table the code reads from one element before its start (its index starts at 1: "ld hl,$0CF8" for
# note_lengths at 0CF9) is that table, NAME[i - 1], rather than an unnamed one of its own (TMNT's sound program;
# z80/emit.py sets it from the profile's SOUND_COUNTED_FROM_ONE)
COUNTED_FROM_ONE = False
# how many bytes before a table of the program ROM an address the code works from still names it, as
# NAME_ADDRESS - k: the base of a table the code indexes from 1 or more ("ld hl,$0C8A" for pcm_note_pitches at
# 0C96, whose index is at least 12); 0, never (TMNT's sound program: the profile's SOUND_NAMES_BEFORE_TABLES)
NAMES_BEFORE_TABLES = 0
# whether a family of functions within another (stage_7_scene_lift, in stage_7_scene) also names the work RAM as that
# one does, where it has no names of its own; off, the longest family alone names it
NESTED_FAMILIES = False

# whether a read of a loaded table that names no element of it (an index the analysis cannot bound, a few bytes into
# the table, or from before its start) is still read by the table's name, TABLE16(fm_note_pitches, i - 0x2u), not
# through ROM_MACRO and its address (TMNT's sound program: the profile's SOUND_TABLE_REGISTERS); off, it stays so
UNBOUNDED_READS = False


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
