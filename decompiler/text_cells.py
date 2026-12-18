"""The text layer's cells the game writes, as one call of the layer's each with plain values (memory.TEXT_CELL_CALLS,
step 9, t9).

A cell of the text layer (OutRunners' video->text_layer, an array of BOARD_BLOCKS of the "elements" kind
text_layer_cells) is a halfword in the chip's format: the character of the text font in the low bits and the colour
(the palette) in the high ones, the colour starting at the option's "shift" (9). The game writes the packed word:
a constant (cell[0] = 0x644Eu), a character plus a coloured base (number + 0x6A30u: '0' in colour 0x35), a byte of a
text or-ed into a colour (0x6400u | character), or a variable that holds one of those. In a function of the option the
C calls the layer instead with the cell, the character and the colour apart (video_text(cell, number + 0x30u, 0x35u)),
and a variable that held a packed value holds the character only (drawn_character = 0x15u; ... drawn_character++).
The PC's back-end (runtime/src/video_devices.c) writes the board's word back as character + (colour << shift), cut to
16 bits: the same word for every value the original wrote, since the split only moves the constants' high bits out of
the sum (the arithmetic is the same modulo 2^16) and an or is taken only where its two sides have no bit in common.

What is checked (each stops the decompile): in a function of the option every store into a cell is one the rule
takes: of 16 bits, of a value whose colour is a constant the split finds (constants, adds, an or of a constant colour
with a value that fits the character's bits, registers and temporaries through all their definitions); of 32 bits only
a constant (two cells); a value with no colour (0) that is not a constant nor fits the character's bits (it may hold
a colour the rule cannot tell); a variable whose definitions give it different colours, or whose loop adds a colour;
a variable the rule changes that anything but the rule's stores and its own definitions reads. After the C, a function
of the option with no store the rule took.

Step 9, t9b (the entry's optional keys): "attributes" names members of native records (struct.member) that hold a text's
attribute byte, the cells' high byte: the colour above the character's ninth bit. The loader makes two members of it
(ROM_MEMBER_BITS: the colour, byte >> (shift - 8), and the high bits of the character, the rest), and the rule reads
them where the C made the cell's high byte of it (attribute << 8): the character's part (character_high << 8) and a
colour no constant gives, which the C keeps in a variable of its own (colour = text_record->colour) from where the
value is made. Any other read of such a member stops the decompile (it has none in the struct). The flip call takes a
cell xor-ed in place with a value of a colour the rule tells (cell[0] ^= character: the network check's blinks). "fill"
names the layer's call for a fill of cells with one value (fill_halfwords of the layer's array: video_text_fill(cell,
count, character, colour)), in the option's functions and in those "fill_functions" names (only their fills).

Step 9, t9d (with memory.CELL_PARAMETERS, cell_params.py): "mask" names the layer's call for a cell and-ed in place with
a constant whose value is only tested against 0 afterwards (v = cell[0] & k; cell[0] = v: the character's and the
colour's bits kept apart, the call saying whether the cell shows something), "colour_or" the one for a cell or-ed in
place with a colour parameter's colour (cell[0] |= colour << 8: the test mode's colour_line)."""
import re

from v60 import ir

from . import memory
from . import cell_params
from . import cell_records    # (step 9, t9e)

taken = set()    # (kind, function name) the C writes calls in: decompile.py's guard
WRAPS = ("zext", "fits", "trunc")
SPLIT = {}       # (struct, offset) of an attribute member the loader splits -> (kind, its name, colour's, character's)
fills = set()    # (kind, function name) a fill of the layer's call was written in (fill_functions' guard)


def refuse(writer, text):
    raise SystemExit(f"TEXT_CELL_CALLS: {writer.function.name}: {text}")


class Plan:
    """What the rule does to one function, worked out once (the function's IR is shared by its writers)."""

    def __init__(self, kind, entry):
        self.kind = kind
        self.entry = entry
        self.stores = {}      # id(a store the rule takes) -> [(character node, colour)], one for each cell it writes
        self.changes = {}     # id(an assignment the rule changes) -> (it, the character node, the colour)
        self.flips = {}       # id(a flip's assignment, v = cell[0] ^ k) -> (its store, the character's bits, the colour's)
        self.quiet = set()    # ids of the stores a flip's call takes (they print nothing)
        self.recolours = {}   # id(a store of the cell's own character in another colour) -> the colour
        self.xors = {}        # id(a store of the cell xor-ed with a value) -> (its character node, its colour), t9b
        self.inside = False   # True while the writer prints a statement for the rule (its own text)
        self.helds = []       # the Held colours (t9b)
        self.bytes = {}       # id(a store of a value whose two bytes give the cell) -> its variable (CELL_PARAMETERS)
        self.masks = {}       # id(a mask's assignment, v = cell[0] & k) -> (its store, the bits kept), step 9 t9d
        self.ors = {}         # id(a store of the cell or-ed with a colour parameter's colour) -> the colour, step 9 t9d
        self.pairs = {}       # id(a store of a record of two cells) -> cell_records.pair's, step 9 t9e


def entry_of(name):
    for kind, entry in sorted(memory.TEXT_CELL_CALLS.items()):
        if name in entry["functions"]:
            return kind, entry
    return None, None


def fill_entry_of(name):
    """(kind, entry) of the option whose fill call a fill in function 'name' becomes, else (None, None)."""
    for kind, entry in sorted(memory.TEXT_CELL_CALLS.items()):
        if "fill" in entry and (name in entry["functions"] or name in entry.get("fill_functions", ())):
            return kind, entry
    return None, None


def block_of(kind):
    return next(block for block in memory.board_arrays() if block[2] == kind)


def is_cell(writer, kind, access):
    """True for a Store or a Load of a cell of the kind's array: through a pointer pointers.py places in it, or at a
    constant address inside it."""
    field = writer.fields.get(id(access))
    if field is not None and field[0] == kind:
        return True
    address = access.address
    while isinstance(address, ir.Op) and address.name in WRAPS:
        address = address.args[0]
    start, _member, _kind, count = block_of(kind)
    return isinstance(address, ir.Const) and start <= (address.value & 0xFFFFFF) < start + count * 2


def plan(writer):
    """Works out (once) what memory.TEXT_CELL_CALLS does to the writer's function."""
    if not memory.TEXT_CELL_CALLS:
        return None
    done = getattr(writer.function, "text_cell_plan", None)
    if done is not None:
        writer.text_cell_plan = done
        return done
    kind, entry = entry_of(writer.function.name)
    if kind is None:
        writer.function.text_cell_plan = writer.text_cell_plan = False
        return False
    found = Plan(kind, entry)
    splitter = Splitter(writer, entry["shift"], found)
    if "flip" in entry:
        splitter.flips()
    if memory.CELL_PARAMETERS:
        cell_params.masks(splitter)    # (v = cell[0] & k written back: the layer's mask, step 9 t9d)
    for block in writer.function.blocks.values():
        for statement in block.statements:
            if not isinstance(statement, ir.Store) or not is_cell(writer, kind, statement):
                continue
            if id(statement) in found.quiet:
                continue
            xor = splitter.xor_store(statement) if "flip" in entry else None
            if xor is not None:
                found.xors[id(statement)] = xor
                continue
            ored = cell_params.or_store(splitter, statement) if memory.CELL_PARAMETERS else None
            if ored is not None:
                found.ors[id(statement)] = ored    # (cell[0] |= colour: the layer's colour_or, step 9 t9d)
                continue
            colour = splitter.recolour(statement) if "colour" in entry else None
            if colour is not None:
                found.recolours[id(statement)] = colour
                continue
            held = cell_params.byte_cell(writer, statement) if memory.CELL_PARAMETERS else None
            if held is not None:
                found.bytes[id(statement)] = held[0]    # (a "colours" parameter's bytes, step 9 t9d)
                continue
            pair = cell_records.pair(writer, statement) if memory.CELL_RECORDS and statement.bits == 32 else None
            if pair is not None:
                found.pairs[id(statement)] = pair    # (a record of two cells, step 9 t9e)
                continue
            if statement.bits == 32:
                value = unwrap(statement.value)
                if not isinstance(value, ir.Const):
                    refuse(writer, "a store of 32 bits into two cells of a value that is no constant")
                cells = [splitter.constant(value.value & 0xFFFF), splitter.constant(value.value >> 16)]
            elif statement.bits == 16:
                character, colour, bound = splitter.split(statement.value)
                if isinstance(colour, tuple):
                    refuse(writer, "a cell's value whose colour only a loop gives")
                if colour == 0 and not isinstance(character, ir.Const) \
                        and (bound is None or bound >= 1 << entry["shift"]):
                    refuse(writer, "a cell's value with no colour of a constant's that may not fit the character's "
                                   "bits (its colour cannot be told)")
                cells = [(character, colour)]
            else:
                refuse(writer, f"a store of {statement.bits} bits into a cell")
            found.stores[id(statement)] = cells
    splitter.check_readers()
    splitter.check_held()
    if memory.CELL_PARAMETERS:
        cell_params.check_pairs(writer, found.bytes)
    found.helds = splitter.helds
    if found.stores or found.flips or found.recolours or found.xors or found.bytes or found.masks or found.ors \
            or found.pairs:
        taken.add((kind, writer.function.name))
    writer.function.text_cell_plan = writer.text_cell_plan = found
    return found


def unwrap(node):
    while isinstance(node, ir.Op) and node.name in WRAPS and node.args[0].bits >= 16:
        node = node.args[0]
    return node


class Held:
    """A colour no constant gives (t9b): the colour member the loader split out of an attribute byte, read where the C
    made the cell's high byte of it (the Load of the byte in 'definition', None where a store's value reads it); the C
    keeps it in a variable of its own, named when the definition is printed."""

    def __init__(self, load, split, definition):
        self.load = load
        self.split = split              # SPLIT's (kind, the member's name, the colour's, the character's)
        self.definition = definition    # the assignment whose value reads the byte, or None
        self.name = None                # the C's variable, once its definition is printed


class Splitter:
    """A value written into a cell as (its character, its colour, a bound of the character or None)."""

    def __init__(self, writer, shift, found):
        self.writer = writer
        self.shift = shift
        self.mask = (1 << shift) - 1
        self.found = found
        self.webs = {}        # id(an assignment) -> (character node, colour or ("self", 0)), worked out or in progress
        self.pending = set()  # ids of the assignments being worked out (a loop reaches one again)
        self.within = []      # the assignments being worked out, innermost last (where a Held's byte is read)
        self.helds = []       # the Held colours found

    def constant(self, value):
        value &= 0xFFFF
        return ir.Const(value & self.mask, 16), value >> self.shift

    def split(self, node):
        """(character, colour, bound) of 'node': the colour an int, or ("self", 0) for a loop's own variable."""
        from . import draw_calls
        node = unwrap(node)
        if isinstance(node, ir.Op) and node.name in ("add", "sub", "or") and len(node.args) != 2:
            refuse(self.writer, f"a cell's value of an {node.name} of {len(node.args)} values")
        if node.bits < 16:
            return node, 0, (1 << node.bits) - 1    # (a byte: a character, no colour of its own)
        if isinstance(node, ir.Op) and node.name in WRAPS:
            return node, 0, (1 << node.args[0].bits) - 1    # (a byte widened: likewise)
        if isinstance(node, ir.Const):
            character, colour = self.constant(node.value)
            return character, colour, character.value
        if isinstance(node, ir.Op) and node.name == "shl" and memory.CELL_PARAMETERS:
            found = cell_params.shifted(self, node) or cell_params.made_attribute(self, node)
            if found is not None:
                return found    # (a colour parameter's attribute byte, or one a register makes, step 9 t9d)
        if isinstance(node, ir.Op) and node.name == "shl" and SPLIT:
            return self.attribute(node)
        if isinstance(node, ir.Op) and node.name == "and" and SPLIT:
            return self.kept_colour(node)
        if isinstance(node, ir.Op) and node.name == "or" and memory.CELL_PAIR_PARAMETERS:
            from . import cell_pairs
            found = cell_pairs.cell_or(self, node)
            if found is not None:
                return found    # (a cell handed whole: its loop's character or-ed with its colour, step 9 t9f)
        if isinstance(node, ir.Op) and node.name == "or" and memory.CELL_CHARACTER_BYTES:
            from . import cell_bytes
            found = cell_bytes.cell_or(self, node)
            if found is not None:
                return found    # (a "cell" parameter's colour or-ed with a character, step 9 t9f)
        if isinstance(node, ir.Op) and node.name == "or" and SPLIT \
                and not any(isinstance(unwrap(arg), ir.Const) for arg in node.args):
            return self.disjoint_or(node)
        if isinstance(node, ir.Op) and node.name == "add":
            parts = [self.split(arg) for arg in node.args]
            colour = add_colours(self.writer, parts[0][1], parts[1][1])
            characters = [part[0] for part in parts]
            if any(isinstance(character, ir.Const) and character.value == 0 for character in characters):
                character = next((c for c in characters if not (isinstance(c, ir.Const) and c.value == 0)),
                                 characters[0])
            else:
                character = ir.op("add", characters, node.bits)
            bound = parts[0][2] + parts[1][2] if parts[0][2] is not None and parts[1][2] is not None else None
            return character, colour, bound
        if isinstance(node, ir.Op) and node.name == "sub":
            first, second = (self.split(arg) for arg in node.args)
            if second[1] != 0:
                refuse(self.writer, "a cell's value that takes a colour away")
            if isinstance(second[0], ir.Const) and second[0].value == 0:
                return first[0], first[1], first[2]
            return ir.op("sub", (first[0], second[0]), node.bits), first[1], None
        if isinstance(node, ir.Op) and node.name == "or" and any(isinstance(unwrap(arg), ir.Const) for arg in node.args):
            constant = next(unwrap(arg) for arg in node.args if isinstance(unwrap(arg), ir.Const))
            other = next(arg for arg in node.args if unwrap(arg) is not constant)
            character, colour, bound = self.split(other)
            found = cell_params.or_constant(self, constant, character, colour, bound) \
                if memory.CELL_PARAMETERS else None
            if found is not None:
                return found    # ('0' in a colour parameter's colour, step 9 t9d)
            if constant.value & self.mask or colour != 0 or bound is None or bound > self.mask:
                refuse(self.writer, f"an or of 0x{constant.value:X} with a value that may share bits with it")
            return character, (constant.value & 0xFFFF) >> self.shift, bound
        if isinstance(node, (ir.Reg, ir.Temp)):
            return self.variable(node)
        if isinstance(node, (ir.Load, ir.Stack)):
            return node, 0, None
        refuse(self.writer, f"a cell's value of a shape the rule does not take ({type(node).__name__} "
                            f"{getattr(node, 'name', '')})")

    def variable(self, node):
        """A register or a temporary: its definitions' colours, all one; the definitions changed where it is not 0."""
        from . import draw_calls
        sources = draw_calls.sources(self.writer, node)
        if not sources:
            refuse(self.writer, "a cell's value from a variable with no definition the rule sees")
        colours, bounds = set(), []
        loop = False
        for _key, assignment in sources:
            if assignment is None and memory.CELL_PARAMETERS and cell_params.starts_blank(self.writer, _key):
                continue    # (a local before its attribute byte: 0, its colour variable 0, step 9 t9d)
            if assignment is None:
                colours.add(0)    # (a parameter or a call's result: a value of its own, no colour taken out)
                bounds.append(None)
                continue
            if id(assignment) in self.pending:
                loop = True
                continue
            if id(assignment) not in self.webs:
                self.pending.add(id(assignment))
                self.within.append(assignment)
                try:
                    character, colour, bound = self.split(assignment.value)
                finally:
                    self.pending.discard(id(assignment))
                    self.within.pop()
                self.webs[id(assignment)] = (assignment, character, colour, bound)
            _assignment, _character, colour, bound = self.webs[id(assignment)]
            colours.add(colour)
            bounds.append(bound)
        own = {colour for colour in colours if isinstance(colour, tuple)}
        if any(colour != ("self", 0) for colour in own):
            refuse(self.writer, "a variable whose loop adds a colour to it")
        plain = colours - own
        if len(plain) > 1:
            refuse(self.writer, f"a variable whose definitions give it colours {sorted(plain)}")
        colour = next(iter(plain)) if plain else ("self", 0)
        if (loop or own) and not plain:
            return node, ("self", 0), None
        for _key, assignment in sources:
            if assignment is not None and id(assignment) in self.webs and colour != 0:
                _a, character, _c, _b = self.webs[id(assignment)]
                change = self.found.changes.get(id(assignment))
                if change is not None and change[2] != colour:
                    refuse(self.writer, "a variable's definition the rule would give two colours")
                self.found.changes[id(assignment)] = (assignment, character, colour)
        bound = None if loop or any(b is None for b in bounds) else max(bounds)
        return node, colour, bound

    def attribute(self, node):
        """(character, colour, bound) of an attribute byte shifted into a cell's high byte (attribute << 8): the
        character's high bits (character_high << 8) and the colour member, a Held (t9b)."""
        byte = unwrap(node.args[0])
        while isinstance(byte, ir.Op) and byte.name in WRAPS:
            byte = byte.args[0]
        field = self.writer.fields.get(id(byte)) if isinstance(byte, ir.Load) else None
        split = SPLIT.get(tuple(field[:2])) if field is not None and len(field) >= 2 else None
        if split is None or split[0] != self.found.kind or not isinstance(node.args[1], ir.Const) \
                or node.args[1].value != 8 or byte.bits != 8:
            refuse(self.writer, "a cell's value of a shift that is no attribute byte the loader splits put into the "
                                "cell's high byte")
        held = Held(byte, split, self.within[-1] if self.within else None)
        self.helds.append(held)
        return node, held, ((1 << (self.shift - 8)) - 1) << 8

    def kept_colour(self, node):
        """(character, colour, bound) of a value and-ed with a mask that keeps every bit of the colour (cell & ~0xFFu,
        the character's low byte cleared): the character and-ed with it, the colour the value's (t9b)."""
        mask = next((unwrap(arg) for arg in node.args if isinstance(unwrap(arg), ir.Const)), None)
        other = next((arg for arg in node.args if not isinstance(unwrap(arg), ir.Const)), None)
        if len(node.args) != 2 or mask is None or other is None or (mask.value | self.mask) & 0xFFFF != 0xFFFF:
            refuse(self.writer, "a cell's value and-ed with a mask that does not keep its colour")
        character, colour, bound = self.split(other)
        kept = mask.value & self.mask
        return ir.op("and", (character, mask), node.bits), colour, kept if bound is None else min(bound, kept)

    def disjoint_or(self, node):
        """(character, colour, bound) of an or of two values with no bit in common: one's low bits known clear (the
        character's high part with its colour), the other below them and of no colour of its own (a byte) (t9b)."""
        if len(node.args) != 2:
            refuse(self.writer, f"a cell's value of an or of {len(node.args)} values")
        parts = [self.split(arg) for arg in node.args]
        for high, low, part, other in ((0, 1, parts[0], parts[1]), (1, 0, parts[1], parts[0])):
            if other[1] == 0 and other[2] is not None and other[2] < 1 << self.low_clear(node.args[high], set()):
                bound = part[2] + other[2] if part[2] is not None else None
                return ir.op("or", (part[0], other[0]) if high == 0 else (other[0], part[0]), node.bits), part[1], bound
        refuse(self.writer, "an or of two values that may share bits")

    def low_clear(self, node, seen):
        """How many low bits of 'node' are known 0 (through its definitions where it is a variable)."""
        from . import draw_calls
        node = unwrap(node)
        if isinstance(node, ir.Const):
            value = node.value & 0xFFFF
            return 16 if value == 0 else (value & -value).bit_length() - 1
        if isinstance(node, ir.Op) and node.name == "shl" and isinstance(node.args[1], ir.Const):
            return min(16, node.args[1].value + self.low_clear(node.args[0], seen))
        if isinstance(node, ir.Op) and node.name == "and":
            return max(self.low_clear(arg, seen) for arg in node.args)
        if isinstance(node, ir.Op) and node.name in ("or", "xor"):
            return min(self.low_clear(arg, seen) for arg in node.args)
        if isinstance(node, (ir.Reg, ir.Temp)):
            found = 16
            for _key, assignment in draw_calls.sources(self.writer, node):
                if assignment is None and memory.CELL_CHARACTER_BYTES and cell_params.starts_blank(self.writer, _key):
                    continue    # (a local's start, 0 in the C: step 9 t9f)
                if assignment is None:
                    return 0
                if id(assignment) in seen:
                    continue
                seen.add(id(assignment))
                found = min(found, self.low_clear(assignment.value, seen))
            return found
        return 0

    def xor_store(self, statement):
        """(character, colour) of a store of the cell xor-ed with a value of a colour the rule tells (cell[0] ^=
        character), the flip call's; None for any other store (t9b)."""
        if statement.bits != 16:
            return None
        value = unwrap(statement.value)
        if not (isinstance(value, ir.Op) and value.name == "xor" and len(value.args) == 2):
            return None
        block = self.block_of(statement)
        read = next((arg for arg in value.args if self.same_cell_read(arg, statement, block)), None)
        if read is None:
            return None
        other = next(arg for arg in value.args if arg is not read)
        if isinstance(unwrap(other), ir.Const):
            return None    # (a constant's: the blinks' rule, flips())
        character, colour, bound = self.split(other)
        if isinstance(colour, tuple):
            refuse(self.writer, "a cell's flip whose colour only a loop gives")
        if colour == 0 and (bound is None or bound > self.mask):
            refuse(self.writer, "a cell's flip with a value of no colour of a constant's that may not fit the "
                                "character's bits")
        return character, colour

    def check_held(self):
        """Stops where a Held colour cannot be kept: read by a store's value itself (no variable to keep it in)."""
        if len({id(held.definition) for held in self.helds}) > 1:
            refuse(self.writer, "two definitions that read an attribute byte the loader splits (one colour variable)")
        for held in self.helds:
            if held.definition is None:
                refuse(self.writer, "an attribute byte the loader splits read by a cell's value itself (the rule keeps "
                                    "its colour from a variable's definition)")

    def same_cell_read(self, node, statement, block, reader=None):
        """True where 'node' reads, in 'block', the cell 'statement' writes: a Load of it in 'reader' (the statement
        that holds the read, 'statement' itself by default), or a temporary set to one before, with no store nor a
        write of the address's registers between the read and 'statement'."""
        node = unwrap(node)
        statements = block.statements
        position = next(at for at, each in enumerate(statements) if each is statement)
        if isinstance(node, ir.Load):
            reader = statement if reader is None else reader
            start = next((at for at, each in enumerate(statements) if each is reader), None)
            load = node
        elif isinstance(node, ir.Temp):
            start = next((at for at in range(position - 1, -1, -1) if isinstance(statements[at], ir.SetTemp)
                          and statements[at].temp.name == node.name), None)
            load = statements[start].value if start is not None else None
        else:
            return False
        if start is None or start > position or not isinstance(load, ir.Load) or load.bits != 16 \
                or load.address != statement.address:
            return False
        registers = {reg.index for reg in ir.walk(statement.address) if isinstance(reg, ir.Reg)}
        for between in statements[start + (start < position):position]:
            if not isinstance(between, (ir.SetReg, ir.SetTemp, ir.SetFlag)) \
                    or isinstance(between, ir.SetReg) and between.index in registers:
                refuse(self.writer, "a cell read and written back with a write in between")
        return True

    def block_of(self, statement):
        return next(block for block in self.writer.function.blocks.values()
                    if any(each is statement for each in block.statements))

    def flips(self):
        """The cursor's blinks: a cell read, xor-ed with a constant and written back in one block (v = cell[0] ^ k;
        cell[0] = v;), v read besides only as tested against 0: the layer's flip call (the character's and the
        colour's bits apart) says whether the cell shows something afterwards."""
        from . import draw_calls
        writer, kind = self.writer, self.found.kind
        uses = None
        for block in writer.function.blocks.values():
            for statement in block.statements:
                if not isinstance(statement, ir.Store) or statement.bits != 16 or not is_cell(writer, kind, statement):
                    continue
                value = unwrap(statement.value)
                if not isinstance(value, (ir.Reg, ir.Temp)):
                    continue
                sources = draw_calls.sources(writer, value)
                if len(sources) != 1 or sources[0][1] is None:
                    continue
                assignment = sources[0][1]
                xor = unwrap(assignment.value)
                if not (isinstance(xor, ir.Op) and xor.name == "xor" and len(xor.args) == 2):
                    continue
                constant = next((unwrap(arg) for arg in xor.args if isinstance(unwrap(arg), ir.Const)), None)
                other = next((arg for arg in xor.args if not isinstance(unwrap(arg), ir.Const)), None)
                if constant is None or other is None:
                    continue
                if not any(each is assignment for each in block.statements):
                    refuse(writer, "a cell's flip whose xor is in another block than its store")
                if not self.same_cell_read(other, statement, block, assignment):
                    continue
                uses = uses if uses is not None else draw_calls.uses_of(writer)
                if any(draw_calls.key_of(writer, assignment) in definitions
                       for definitions in writer.vars.implicit.values()):
                    refuse(writer, "a cell's flip whose value a call or the function's end reads (a parameter, a result)")
                for reader, node in uses.get(draw_calls.key_of(writer, assignment), ()):
                    if reader is not statement and not zero_tests_only(reader, node):
                        refuse(writer, "a cell's flip whose value is read otherwise than tested against 0")
                character, colour = self.constant(constant.value)
                self.found.flips[id(assignment)] = (statement, character.value, colour)
                self.found.quiet.add(id(statement))

    def recolour(self, statement):
        """The colour of a store of the cell's own character in a constant colour (cell[0] = (cell[0] & 0x1FFu) |
        0x6400u), else None."""
        if statement.bits != 16:
            return None
        value = unwrap(statement.value)
        if not (isinstance(value, ir.Op) and value.name == "or" and len(value.args) == 2):
            return None
        constant = next((unwrap(arg) for arg in value.args if isinstance(unwrap(arg), ir.Const)), None)
        masked = next((unwrap(arg) for arg in value.args if not isinstance(unwrap(arg), ir.Const)), None)
        if constant is None or not (isinstance(masked, ir.Op) and masked.name == "and" and len(masked.args) == 2):
            return None
        mask = next((unwrap(arg) for arg in masked.args if isinstance(unwrap(arg), ir.Const)), None)
        read = next((arg for arg in masked.args if not isinstance(unwrap(arg), ir.Const)), None)
        if mask is None or read is None or not self.same_cell_read(read, statement, self.block_of(statement)):
            return None
        if mask.value & 0xFFFF != self.mask or constant.value & self.mask:
            refuse(self.writer, f"a cell's recolour that keeps 0x{mask.value & 0xFFFF:X} of it and ors in "
                                f"0x{constant.value:X}, not its character and a colour")
        return (constant.value & 0xFFFF) >> self.shift

    def check_readers(self):
        """Stops where a definition the rule changes is read by anything but its stores and the definitions it
        changes."""
        from . import draw_calls
        if not self.found.changes:
            return
        uses = draw_calls.uses_of(self.writer)
        allowed = set(self.found.stores) | set(self.found.changes) | set(self.found.recolours) | set(self.found.xors) \
            | set(self.found.ors)
        implicit = {}
        for (statement_id, _index), definitions in self.writer.vars.implicit.items():
            for definition in definitions:
                implicit.setdefault(definition, statement_id)
        for assignment, _character, _colour in self.found.changes.values():
            if draw_calls.key_of(self.writer, assignment) in implicit:
                reader = next((each for block in self.writer.function.blocks.values()
                               for each in block.statements + [block.end]
                               if id(each) == implicit[draw_calls.key_of(self.writer, assignment)]), None)
                refuse(self.writer, f"a variable the rule gives its character only is read by a "
                                    f"{type(reader).__name__} (a parameter, a result)")
            for reader, node in uses.get(draw_calls.key_of(self.writer, assignment), ()):
                if id(reader) not in allowed and not self.low_bits_only(reader, node):
                    refuse(self.writer, f"a variable the rule gives its character only is read by a "
                                        f"{type(reader).__name__} that is no store of a cell's")

    def low_bits_only(self, statement, node):
        """True where every read of 'node' in 'statement' takes only bits below the colour's (a byte of it): the
        character holds those bits as the packed value did."""
        found = []

        def visit(expression, parent):
            if expression is node:
                found.append(parent)
                return
            for child in ir.children(expression):
                visit(child, expression)

        for expression in ir.statement_expressions(statement):
            visit(expression, None)
        for parent in found:
            if isinstance(parent, ir.Op) and parent.name == "trunc" and parent.bits <= self.shift:
                continue
            if isinstance(parent, ir.Op) and parent.name == "and" and any(
                    isinstance(arg, ir.Const) and not arg.value & ~self.mask for arg in parent.args):
                continue
            return False
        return bool(found)


def zero_tests_only(statement, node):
    """True where every read of 'node' in 'statement' compares it with 0 (if (v != 0u)): what a flip's call says."""
    found = []

    def visit(expression, parent):
        if expression is node:
            found.append(parent)
            return
        for child in ir.children(expression):
            visit(child, expression)

    for expression in ir.statement_expressions(statement):
        visit(expression, None)
    return bool(found) and all(isinstance(parent, ir.Op) and parent.name in ("eq", "ne") and any(
        isinstance(unwrap(arg), ir.Const) and unwrap(arg).value == 0 for arg in parent.args) for parent in found)


def colour_text(colour, writer=None):
    if isinstance(colour, Held):
        return held_name(writer, colour)
    if cell_params.is_colour(colour):
        return colour.name    # (the parameter, step 9 t9d)
    return f"0x{colour:X}u" if colour else "0u"


def held_name(writer, held):
    """The C's variable that keeps a Held colour: colour, or another name where the function has one (t9b)."""
    if held.name is None:
        names = set(writer.widths) | set(writer.temps.values()) | set(writer.local_pointers) \
            | {writer.emitter.param_name(writer.entry, value) for value in writer.params}
        held.name = next((name for name in ("colour", "text_colour", "cell_colour") if name not in names), None)
        if held.name is None:
            refuse(writer, "no name for the colour variable (colour, text_colour and cell_colour are taken)")
    writer.widths.setdefault(held.name, 8)    # (declared with the function's variables: a colour, 0-127)
    return held.name


def add_colours(writer, first, second):
    if isinstance(first, tuple) or isinstance(second, tuple):
        own = first if isinstance(first, tuple) else second
        other = second if own is first else first
        if other != 0:
            refuse(writer, "a variable whose loop adds a colour to it")
        return own
    if first and second:
        refuse(writer, "a cell's value that adds two colours")
    return first or second


def cell_place(text):
    """The cell's place for the call from the left side of a store's line: cell for cell[0], &cell[n] for the rest."""
    match = re.fullmatch(r"([A-Za-z_]\w*)\[0\]", text)
    return match.group(1) if match else f"&{text}"


def store(writer, statement):
    """The lines of a store the rule takes: the layer's call for each cell it writes; else None."""
    found = plan(writer)
    if not found or found.inside:
        return None
    if id(statement) in found.quiet:
        return []    # (the flip's call wrote it)
    if id(statement) in found.bytes:
        character, colour = cell_params.byte_cell_text(writer, found.bytes[id(statement)])
        match = re.fullmatch(r"(.+?) = (.+);", own_lines(found, writer, statement)[0].strip())
        return [f"{found.entry['call']}({cell_place(match.group(1))}, {character}, {colour});"]
    if id(statement) in found.pairs:
        return cell_records.lines(writer, statement, found.pairs[id(statement)], found.entry["call"])    # (step 9 t9e)
    if id(statement) in found.ors:
        match = re.fullmatch(r"(.+?) \|= (.+);", own_lines(found, writer, statement)[0].strip())
        if match is None:
            refuse(writer, "a cell's colour or-ed in printed otherwise than as |=")
        colour = colour_text(found.ors[id(statement)], writer)
        return [f"{found.entry['colour_or']}({cell_place(match.group(1))}, {colour});"]
    if id(statement) not in found.stores and id(statement) not in found.recolours \
            and id(statement) not in found.xors:
        return None
    lines = own_lines(found, writer, statement)
    if id(statement) in found.xors:
        # (cell[0] ^= character: the flip call, its result not read; t9b)
        match = re.fullmatch(r"(.+?) \^= (.+);", lines[0].strip()) if len(lines) == 1 else None
        if match is None:
            refuse(writer, f"a cell's flip printed as {lines}")
        character, colour = found.xors[id(statement)]
        return [f"{found.entry['flip']}({cell_place(match.group(1))}, {writer.stored(character, 16)}, "
                f"{colour_text(colour, writer)});"]
    if id(statement) in found.recolours:
        match = re.fullmatch(r"(.+?) = (.+);", lines[0].strip()) if len(lines) == 1 else None
        if match is None:
            refuse(writer, f"a cell's recolour printed as {lines}")
        return [f"{found.entry['colour']}({cell_place(match.group(1))}, {colour_text(found.recolours[id(statement)])});"]
    cells = found.stores[id(statement)]
    matches = [re.fullmatch(r"(.+?) = (.+);", line.strip()) for line in lines]
    if len(matches) != len(cells) or not all(matches):
        refuse(writer, f"a store into a cell printed as {lines}, not {len(cells)} assignment(s)")
    call = found.entry["call"]
    result = []
    for match, (character, colour) in zip(matches, cells):
        text = writer.stored(character, 16)
        result.append(f"{call}({cell_place(match.group(1))}, {text}, {colour_text(colour, writer)});")
    return result


def own_lines(found, writer, statement):
    """The writer's own lines of a statement (the rule out of the way)."""
    found.inside = True
    try:
        return writer.statement(statement)
    finally:
        found.inside = False


def assignment(writer, statement):
    """The lines of an assignment the rule changes (its value's character only, or a flip's call); else None."""
    halved = cell_params.assignment(writer, statement) if memory.CELL_PARAMETERS else None
    if halved is not None:
        return halved    # (a caller's attribute byte as the colour, step 9 t9d)
    found = plan(writer)
    if not found or found.inside:
        return None
    flip = found.flips.get(id(statement))
    if flip is not None:
        store_statement, character, colour = flip
        stored = own_lines(found, writer, store_statement)
        own = own_lines(found, writer, statement)
        cell = re.fullmatch(r"(.+?) = (.+);", stored[0].strip()) if len(stored) == 1 else None
        name = re.fullmatch(r"(.+?) = (.+);", own[-1].strip()) if own else None
        if cell is None or name is None:
            refuse(writer, f"a cell's flip printed as {own} and {stored}")
        return own[:-1] + [f"{name.group(1)} = {found.entry['flip']}({cell_place(cell.group(1))}, "
                           f"0x{character:X}u, {colour_text(colour)});"]
    if id(statement) not in found.changes:
        return None
    _statement, character, _colour = found.changes[id(statement)]
    held = next((each for each in found.helds if each.definition is statement), None)
    if held is not None and held.split is None:
        return cell_params.attribute_lines(writer, statement, held, found.entry["shift"])    # (step 9 t9d)
    value = statement.value
    found.inside = True
    if held is None:
        statement.value = character    # (a definition that reads the attribute byte prints as it is, the byte's member
        #                                 named apart below: its character is its value with the colour's bits out)
    writer.text_cell_reading = held is not None
    try:
        lines = writer.statement(statement)
        load = writer.expr(held.load) if held is not None else None
    finally:
        statement.value = value
        found.inside = False
        writer.text_cell_reading = False
    if held is None:
        return lines
    # (the attribute byte's two members: the character's high bits where the C read the byte, the colour into its own
    # variable first; t9b)
    _kind, member, colour_member, high_member = held.split
    match = re.fullmatch(r"(.*(?:->|\.))" + re.escape(member), load)
    if match is None or sum(line.count(load) for line in lines) != 1:
        refuse(writer, f"an attribute byte the loader splits read as {load} in {lines}")
    lines = [line.replace(load, match.group(1) + high_member) for line in lines]
    return [f"{held_name(writer, held)} = {match.group(1) + colour_member};"] + lines


def member_read(writer, struct, offset):
    """Stops where the C reads an attribute byte the loader splits (SPLIT) otherwise than as the rule does (t9b)."""
    split = SPLIT.get((struct, offset))
    if split is not None and not getattr(writer, "text_cell_reading", False):
        refuse(writer, f"{struct}'s {split[1]}, an attribute byte the loader splits into {split[2]} and {split[3]}, "
                       "read otherwise than as a cell's colour")


def split_members(kind, members):
    """The native record kind's members with each attribute byte of TEXT_CELL_CALLS' "attributes" as two (decompile.py,
    as ROM_LINK_RECORDS' kinds are made): the colour, its bits from shift - 8 up, and the character's high bits below
    them (ROM_MEMBER_BITS); SPLIT notes them for the C (t9b)."""
    result = list(members)
    for cells, entry in sorted(memory.TEXT_CELL_CALLS.items()):
        for name, (colour, high) in sorted(entry.get("attributes", {}).items()):
            struct, _dot, member = name.partition(".")
            if struct != kind:
                continue
            found = next((each for each in result if each[0] == member), None)
            if found is None or found[2] != "value" or found[3][0] != 8 or found[4] is not None:
                raise SystemExit(f"TEXT_CELL_CALLS: {name} is no single byte of a native record's")
            low = entry["shift"] - 8
            at = result.index(found)
            result[at:at + 1] = [(colour, found[1], "bits", (8, low, 0xFF >> low), None),
                                 (high, found[1], "bits", (8, 0, (1 << low) - 1), None)]
            SPLIT[(kind, found[1])] = (cells, member, colour, high)
    return result


def fill(writer, kind, place, count, value):
    """The layer's fill call for a fill of cells of the kind's array with 'value' (fill_halfwords(cell, count, value)),
    in a function whose fills the option takes; None for any other. The value's definitions are all constants of no
    colour (a blank cell): the character, the variable as it is (t9b)."""
    from . import draw_calls
    cells, entry = fill_entry_of(writer.function.name)
    if cells != kind:
        return None
    definitions = writer.vars.implicit.get((id(writer.current), 26))
    if not definitions:
        refuse(writer, "a fill of cells whose value has no definition the rule sees")
    for definition in definitions:
        assignment = draw_calls.defining(writer, definition)
        constant = unwrap(assignment.value) if assignment is not None else None
        if not isinstance(constant, ir.Const) or constant.value & 0xFFFF > (1 << entry["shift"]) - 1:
            refuse(writer, "a fill of cells with a value that is no constant of no colour")
    fills.add((kind, writer.function.name))
    return f"{entry['fill']}({place}, {count}, {value}, 0u);"


def check_options():
    """Stops where memory.TEXT_CELL_CALLS is not of its shape (decompile.py, before the C)."""
    kinds = {block[2] for block in memory.board_arrays()}
    seen = set()
    for kind, entry in sorted(memory.TEXT_CELL_CALLS.items()):
        if kind not in kinds:
            raise SystemExit(f"TEXT_CELL_CALLS: {kind} is no kind of an array of BOARD_BLOCKS")
        if not {"call", "functions", "shift"} <= set(entry) <= {"call", "functions", "shift", "flip", "colour",
                                                                "attributes", "fill", "fill_functions", "mask",
                                                                "colour_or"}:
            raise SystemExit(f"TEXT_CELL_CALLS: {kind}: an entry names its call, functions and shift, and may name its "
                             f"flip, colour and fill calls, its attributes and its fill functions")
        if "fill_functions" in entry and ("fill" not in entry or not entry["fill_functions"]):
            raise SystemExit(f"TEXT_CELL_CALLS: {kind}: fill functions with no fill call, or none")
        for name, members in sorted(entry.get("attributes", {}).items()):
            struct, dot, member = name.partition(".")
            if not dot or struct not in memory.ROM_LINK_RECORDS or not member or len(members) != 2 \
                    or not all(isinstance(each, str) and each.isidentifier() for each in members):
                raise SystemExit(f"TEXT_CELL_CALLS: {kind}: the attribute {name!r} is no member of a kind of "
                                 f"ROM_LINK_RECORDS with the names of its colour and its character's high bits")
            if entry["shift"] <= 8:
                raise SystemExit(f"TEXT_CELL_CALLS: {kind}: attributes need a colour above the cell's low byte")
        for key in ("call", "flip", "colour", "fill", "mask", "colour_or"):
            if key in entry and (not isinstance(entry[key], str) or not entry[key].isidentifier()):
                raise SystemExit(f"TEXT_CELL_CALLS: {kind}: the {key} {entry[key]!r} is no name of the C")
        if not isinstance(entry["shift"], int) or not 1 <= entry["shift"] <= 15:
            raise SystemExit(f"TEXT_CELL_CALLS: {kind}: the shift {entry['shift']!r} is no bit of a halfword's")
        if not entry["functions"]:
            raise SystemExit(f"TEXT_CELL_CALLS: {kind}: no functions")
        for name in sorted(seen & set(entry["functions"])):
            raise SystemExit(f"TEXT_CELL_CALLS: {name} is a function of two kinds")
        seen |= set(entry["functions"])
        if not memory.BOARD_POINTERS:
            raise SystemExit("TEXT_CELL_CALLS: needs BOARD_POINTERS (the C's pointers into the array)")


def check_used():
    """Stops where a function of memory.TEXT_CELL_CALLS had no store the rule took (decompile.py, after the C)."""
    for kind, entry in sorted(memory.TEXT_CELL_CALLS.items()):
        for function in sorted(entry["functions"]):
            if (kind, function) not in taken:
                raise SystemExit(f"TEXT_CELL_CALLS: {function}, a function of {kind}'s, has no store into a cell "
                                 f"the call takes")
        for function in sorted(entry.get("fill_functions", ())):
            if (kind, function) not in fills:
                raise SystemExit(f"TEXT_CELL_CALLS: {function}, a fill function of {kind}'s, has no fill of cells "
                                 f"the call takes")
        for name in sorted(entry.get("attributes", {})):
            struct, _dot, member = name.partition(".")
            if not any(split[0] == kind and (other, split[1]) == (struct, member) for (other, _o), split in SPLIT.items()):
                raise SystemExit(f"TEXT_CELL_CALLS: {name}, an attribute of {kind}'s, is in no native record kind")
