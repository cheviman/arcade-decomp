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
of the option with no store the rule took."""
import re

from v60 import ir

from . import memory

taken = set()    # (kind, function name) the C writes calls in: decompile.py's guard
WRAPS = ("zext", "fits", "trunc")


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
        self.inside = False   # True while the writer prints a statement for the rule (its own text)


def entry_of(name):
    for kind, entry in sorted(memory.TEXT_CELL_CALLS.items()):
        if name in entry["functions"]:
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
    for block in writer.function.blocks.values():
        for statement in block.statements:
            if not isinstance(statement, ir.Store) or not is_cell(writer, kind, statement):
                continue
            if id(statement) in found.quiet:
                continue
            colour = splitter.recolour(statement) if "colour" in entry else None
            if colour is not None:
                found.recolours[id(statement)] = colour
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
    if found.stores or found.flips or found.recolours:
        taken.add((kind, writer.function.name))
    writer.function.text_cell_plan = writer.text_cell_plan = found
    return found


def unwrap(node):
    while isinstance(node, ir.Op) and node.name in WRAPS and node.args[0].bits >= 16:
        node = node.args[0]
    return node


class Splitter:
    """A value written into a cell as (its character, its colour, a bound of the character or None)."""

    def __init__(self, writer, shift, found):
        self.writer = writer
        self.shift = shift
        self.mask = (1 << shift) - 1
        self.found = found
        self.webs = {}        # id(an assignment) -> (character node, colour or ("self", 0)), worked out or in progress
        self.pending = set()  # ids of the assignments being worked out (a loop reaches one again)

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
            if assignment is None:
                colours.add(0)    # (a parameter or a call's result: a value of its own, no colour taken out)
                bounds.append(None)
                continue
            if id(assignment) in self.pending:
                loop = True
                continue
            if id(assignment) not in self.webs:
                self.pending.add(id(assignment))
                try:
                    character, colour, bound = self.split(assignment.value)
                finally:
                    self.pending.discard(id(assignment))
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
        allowed = set(self.found.stores) | set(self.found.changes) | set(self.found.recolours)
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


def colour_text(colour):
    return f"0x{colour:X}u" if colour else "0u"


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
    if id(statement) not in found.stores and id(statement) not in found.recolours:
        return None
    lines = own_lines(found, writer, statement)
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
        result.append(f"{call}({cell_place(match.group(1))}, {text}, {colour_text(colour)});")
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
    value = statement.value
    found.inside = True
    statement.value = character
    try:
        return writer.statement(statement)
    finally:
        statement.value = value
        found.inside = False


def check_options():
    """Stops where memory.TEXT_CELL_CALLS is not of its shape (decompile.py, before the C)."""
    kinds = {block[2] for block in memory.board_arrays()}
    seen = set()
    for kind, entry in sorted(memory.TEXT_CELL_CALLS.items()):
        if kind not in kinds:
            raise SystemExit(f"TEXT_CELL_CALLS: {kind} is no kind of an array of BOARD_BLOCKS")
        if not {"call", "functions", "shift"} <= set(entry) <= {"call", "functions", "shift", "flip", "colour"}:
            raise SystemExit(f"TEXT_CELL_CALLS: {kind}: an entry names its call, functions and shift, and may name its "
                             f"flip and colour calls")
        for key in ("call", "flip", "colour"):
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
