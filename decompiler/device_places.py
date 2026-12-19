"""The places of the board's devices the C keeps (memory.DEVICE_PLACES): a variable that holds a place in a device
holds the device's number and the low half of the place's address, DEVICE_PLACE(DEVICE, offset), not the bus's
address, and reads and writes the device through device_read8_at(place), device_write32_at(place, value)...; where
each device is on the bus is the projection's alone (board_device_windows). A register symbols.txt names is
register_place(NAME). Each device lies in one 64 KB page of the bus (check_devices), so a place's low half is its
address's.

A web of a function's own (variables.py) or a temporary holds a place when every definition of it is one and every
read of it is the place of an access of a device or of a definition of another such web:
  - a constant address in one of memory.DEVICES: DEVICE_PLACE(DEVICE, offset), or register_place(NAME);
  - a device's place in the unit a number picks (memory.DEVICE_UNITS: the screen's palette, (number << 19) |
    (number >> 13) | 0x600000, a rotate of 0 or 1): DEVICE_PLACE(PALETTE_1 + number, offset);
  - another such web or temporary plus or minus a number, or with its low half masked (palette_place & ~0x8000u);
  - one with the low halfword or byte replaced (LINKED(place, link), IN_PAGE(place, low)): the device's offsets
    are its low halfword, so a place's page is its device;
  - one with the bits of a unit's number cleared, where this function's code tells that it is a place of that run of
    units (devices): the same place in the first unit, PLACE_IN(PALETTE_1, screen_2_colour);
  - the end a fill or a copy out of the program's data into a device leaves (R27): such a move takes the place,
    set_halfwords_at(place, count, value), palette_place = copy_table_at(place, table, count).
An access of a memory of a byte for each halfword through the bus (emit.half_bus: the link memory test's cells) is
one of a device's places where its address is one (the link board's memory as LINK_MEMORY).
A read of its low bits is a number (the address's low bits too), also through what keeps low bits low (cell * 2u
into a uint16_t: a sum, a product, a shift left, a mask).
Across functions (choose_all): a parameter holds a place when every call passes one and the function keeps it as
one, a result when every way back hands one and every caller that reads it keeps it as one; a function the C does
not have every call of (the code table's, the tasks', the interrupts'), and any other read by a call, an effect or
the function's end, keep the address. A place is (device << 16) | the low half of its address."""
from v60 import ir

from . import context_constants
from . import cprint
from . import device_arrays, device_moves
from . import device_scopes
from . import memory
from . import pointers

WRAPPERS = ("zext", "fits", "trunc")


def device_of(value, function=None):
    """(name, offset) of the device of memory.DEVICES the bus address 'value' is in, or None: the offset is the low
    half of the address, the device lying in one 64 KB page (check_devices). With 'function', None for a device whose
    constant addresses are no places there (memory.DEVICE_SCOPES)."""
    for start, size, name in memory.DEVICES:
        if start <= value < start + size:
            return (name, value & 0xFFFF) if function is None or device_scopes.allows(name, function) else None
    return None


def check_devices():
    """Each device of memory.DEVICES lies in one 64 KB page of the bus: its place's offset is its address's low half."""
    for start, size, name in memory.DEVICES:
        if not size or start >> 16 != (start + size - 1) >> 16:
            raise SystemExit(f"DEVICES: {name} ({start:06X}, {size:X} bytes) does not lie in one 64 KB page")


def children(node):
    """The expressions right below 'node'."""
    if isinstance(node, ir.Op):
        return list(node.args)
    if isinstance(node, ir.Load):
        return [node.address]
    return []


def unwrap(node):
    while isinstance(node, ir.Op) and node.name in WRAPPERS and node.bits >= 32:
        node = node.args[0]
    return node


def or_terms(node):
    node = unwrap(node)
    if isinstance(node, ir.Op) and node.name == "or" and node.bits == 32:
        return [term for arg in node.args for term in or_terms(arg)]
    return [node]


def unit(node):
    """(first device, number node, the other terms) where 'node' is a place in the unit a number picks
    (memory.DEVICE_UNITS), else None."""
    if not memory.DEVICE_UNITS:
        return None
    terms = or_terms(node)
    for (base, shift), first in memory.DEVICE_UNITS.items():
        bases = [term for term in terms if isinstance(term, ir.Const) and term.value & 0xFFFFFFFF == base]
        lefts = [term for term in terms if isinstance(term, ir.Op) and term.name == "shl" and term.bits == 32
                 and isinstance(term.args[1], ir.Const) and term.args[1].value == shift]
        if len(bases) != 1 or len(lefts) != 1:
            continue
        number = lefts[0].args[0]
        rights = [term for term in terms if isinstance(term, ir.Op) and term.name == "shr" and term.bits == 32
                  and isinstance(term.args[1], ir.Const) and term.args[1].value == 32 - shift
                  and term.args[0] == number]
        if len(rights) != 1:
            continue
        rest = [term for term in terms if term is not bases[0] and term is not lefts[0] and term is not rights[0]]
        return first, number, rest
    return None


def unit_run(first):
    """The devices of the run of units memory.DEVICE_UNITS starts with 'first': (number, name), the number's device at
    base | (number << shift), in the order of memory.DEVICES."""
    for (base, shift), name in memory.DEVICE_UNITS.items():
        if name == first:
            run, starts = [], {start: each for start, _size, each in memory.DEVICES}
            while starts.get(base | (len(run) << shift)) is not None:
                run.append(starts[base | (len(run) << shift)])
            return run
    return []


def unit_clear(node):
    """The first device of a run of units where 'node' is an "and" that clears the bits of the unit's number of
    memory.DEVICE_UNITS and keeps every other bit (screen_2_colour & ~0x80000u: the same place in the first unit),
    else None."""
    if not (isinstance(node, ir.Op) and node.name == "and" and node.bits == 32 and isinstance(node.args[1], ir.Const)):
        return None
    mask = node.args[1].value & 0xFFFFFFFF
    for (_base, shift), first in memory.DEVICE_UNITS.items():
        count = len(unit_run(first))
        bits = ((1 << (count - 1).bit_length()) - 1) << shift if count > 1 else 0
        if bits and mask == 0xFFFFFFFF & ~bits:
            return first
    return None


def kept_high(node):
    """True where 'node' is an "and" whose mask keeps the high half: the same device, the offset masked."""
    return isinstance(node, ir.Op) and node.name == "and" and node.bits == 32 and isinstance(node.args[1], ir.Const) \
        and node.args[1].value & 0xFFFF0000 == 0xFFFF0000


def string_move(statement):
    """True where 'statement' is a string move (MOVCU / MOVCD) whose destination may be a place: a fill upward
    (set_halfwords_at), or a copy, out of the program's data (copy_table_at, copy_table_backward_at, rom_copies.py)
    or not (move_halfwords_at), the helpers that take one."""
    if not (isinstance(statement, ir.Effect) and statement.name == "move_string"):
        return False
    source, length1, _dest, length2, _size, fill, downward = statement.args
    if not isinstance(downward, ir.Const):
        return False
    filling = not downward.value and isinstance(fill, ir.Const) and fill.value and length1 == ir.Const(0, length1.bits)
    return bool(filling) or length1 == length2 \
        or isinstance(source, ir.Const) and memory.program_rom(source.value & 0xFFFFFF)


def upward(statement):
    """True where the string move 'statement' goes up: the end it leaves (MOVE_END) is past its destination, in the
    same device."""
    return isinstance(statement.args[6], ir.Const) and not statement.args[6].value


LOW_OPS = frozenset(("add", "sub", "mul", "and", "or", "xor", "not", "neg", "zext", "sext", "trunc", "fits"))


def low_reads(node):
    """The register and temporary reads under 'node' that reach its low bits only through operations whose low bits
    come from their operands' low bits (a sum, a product, a shift left, a mask: not a shift right, not a load's
    address): under a truncation to the low bits, what of a place they read is the address's (low_bits)."""
    if isinstance(node, (ir.Reg, ir.Temp)):
        return [node]
    if isinstance(node, ir.Op) and node.name == "shl":
        return low_reads(node.args[0])
    if isinstance(node, ir.Op) and node.name in LOW_OPS:
        return [read for arg in node.args for read in low_reads(arg)]
    return []


MOVE_END = 27   # (the register where a string move leaves the address past its last value: copy_table's result)


def low_bits():
    """The bits a place has as low as its address has them: its offset is the address's low half (device_of), so 16
    (a place's low byte is its address's, IN_PAGE(port_b, (uint8_t)port_a); the memory tests' patterns of its low
    half, (uint16_t)tested_address)."""
    return 16


SIMPLE = __import__("re").compile(r"^[\w.\->\[\]]+$|^\w+\([^()]*\)$")


class Places:
    """The webs and temporaries of one function (emit.FunctionWriter 'writer') that hold a place of a device."""

    def __init__(self, writer):
        self.writer = writer
        self.places = set()     # web roots (variables.py) and ("temp", name)
        self.candidates = set()     # (the ones choose is trying)
        self.definitions = {}
        if memory.DEVICE_PLACES and memory.DEVICES:
            self.choose()

    # ---- which values ----

    def key(self, node):
        """The web root or temporary a read 'node' reads, or None (a global of the C, an untracked read)."""
        if isinstance(node, ir.Temp):
            return "temp", node.name
        if isinstance(node, ir.Reg):
            definitions = self.writer.vars.uses.get(id(node))
            if not definitions or not self.writer.own_web(node):
                return None
            return self.writer.vars.webs.find(next(iter(definitions)))
        return None

    def device_field(self, node, statement=None):
        """The entry of memory.DEVICE_FIELDS the Load or Store 'node' (in 'statement') reads or writes: a field of the
        state's, a member of a native record, a table's value; None for any other. One of another width stops."""
        if not memory.DEVICE_FIELDS:
            return None
        fields = getattr(self.writer.emitter, "device_fields", {})
        field = self.writer.fields.get(id(node))
        entry = None
        if field is not None and 2 <= len(field) <= 7 and field[0] in pointers.STRUCTS:
            struct = field[0]
            if struct == "object" and len(field) >= 5:
                family = self.writer.field_family(field, statement)
                struct = f"object.{family}" if family is not None else None
            entry = fields.get((struct, field[1]))
        if entry is None and isinstance(node, ir.Load) and getattr(self.writer.emitter, "device_tables", None):
            found = self.writer.table_read(node.address, node.bits, id(node))
            if found is not None and found[0] in self.writer.emitter.device_tables:
                entry = found[0]
        if memory.DEVICE_FIELD_ARRAYS:
            entry = device_arrays.entry_of(field, entry)    # (an array's element: memory.DEVICE_FIELD_ARRAYS)
        if entry is not None and node.bits != 32:
            raise SystemExit(f"DEVICE_FIELDS: {self.writer.function.name}: {entry} reached {node.bits} bits at a time")
        return entry

    def defined(self, statement):
        """The web root or temporary 'statement' defines with its value, or None."""
        if isinstance(statement, ir.SetTemp):
            return "temp", statement.temp.name
        if isinstance(statement, ir.SetReg):
            index = statement.index
            if index in self.writer.context and index not in self.writer.scratch_context:
                return None
            definition = self.writer.vars.defined.get((id(statement), index))
            return self.writer.vars.webs.find(definition) if definition is not None else None
        return None

    def statements(self):
        for block in self.writer.function.blocks.values():
            for statement in block.statements + ([block.end] if block.end is not None else []):
                yield statement

    def accesses(self, statement):
        """The places of the accesses of a device in 'statement': (access node, its address); a string move's
        destination where it is a device's place (its helper takes the place: set_halfwords_at, copy_table_at)."""
        fields = self.writer.fields
        found = []
        if string_move(statement) and self.leaves(statement.args[2], self.candidates) is not None:
            found.append((statement, statement.args[2]))
        if isinstance(statement, ir.Store) and self.device_field(statement, statement) is not None:
            found.append((statement, statement.value))    # (a field that holds a place, DEVICE_FIELDS)
        if memory.DEVICE_MOVES and device_moves.between(self, statement):
            found.append((statement, statement.args[0]))    # (a move's source, a place: memory.DEVICE_MOVES)
        if isinstance(statement, ir.Store) and id(statement) in fields and fields[id(statement)][0] == "io":
            found.append((statement, fields[id(statement)][2]))
        elif isinstance(statement, ir.Store) and self.writer.half_bus(id(statement)):
            found.append((statement, statement.address))    # (a memory of a byte each halfword, on the bus)
        for expression in ir.statement_expressions(statement):
            for node in ir.walk(expression):
                if isinstance(node, ir.Load) and id(node) in fields and fields[id(node)][0] == "io":
                    found.append((node, fields[id(node)][2]))
                elif isinstance(node, ir.Load) and self.writer.half_bus(id(node)):
                    found.append((node, node.address))
        return found

    def leaves(self, node, places):
        """The reads of 'places' the place 'node' is made of (the ones that carry it), or None where 'node' is no
        place with these."""
        node = unwrap(node)
        if isinstance(node, (ir.Reg, ir.Temp)):
            return [node] if self.key(node) in places else None
        if isinstance(node, ir.Const):
            return [] if device_of(node.value & 0xFFFFFFFF, self.writer.function.name) is not None else None
        if isinstance(node, ir.Load):
            return [node] if self.device_field(node) is not None else None    # (DEVICE_FIELDS: a place)
        if not isinstance(node, ir.Op) or node.bits != 32:
            return None
        if unit(node) is not None:
            return []    # (the unit's number and the offset in it are numbers)
        if node.name == "add":
            carrying = [arg for arg in node.args if self.carries(arg, places)]
            if len(carrying) != 1:
                return None
            return self.leaves(carrying[0], places)
        if node.name == "sub":
            if self.carries(node.args[1], places):
                return None
            return self.leaves(node.args[0], places)
        if kept_high(node):
            return self.leaves(node.args[0], places)
        first = unit_clear(node)
        if first is not None:
            found = self.leaves(node.args[0], places)
            devices = self.devices(node.args[0], places)
            return found if found is not None and devices and devices <= set(unit_run(first)) else None
        if node.name == "or" and len(node.args) == 2:
            # (the page of a place, its low halfword or byte replaced: LINKED, IN_PAGE)
            for kept, low in (node.args, node.args[::-1]):
                kept = unwrap(kept)
                if isinstance(kept, ir.Op) and kept.name == "and" and isinstance(kept.args[1], ir.Const) \
                        and kept.args[1].value & 0xFFFF0000 == 0xFFFF0000 and not self.carries(low, places) \
                        and self.narrow(low):
                    return self.leaves(kept.args[0], places)
            if device_scopes.or_place(self, node) is not None:
                return []    # (a scoped device's address or'd with an offset: memory.DEVICE_SCOPES)
        return None

    def devices(self, node, places, seen=frozenset()):
        """The devices the place 'node' may be in, as far as this function's code tells (a constant's, a unit's
        run, a web's from all of its definitions), or None where it does not (a parameter, a call's result)."""
        node = unwrap(node)
        if isinstance(node, ir.Const):
            found = device_of(node.value & 0xFFFFFFFF, self.writer.function.name)
            return {found[0]} if found is not None else None
        if isinstance(node, (ir.Reg, ir.Temp)):
            key = self.key(node)
            if key not in places or key not in self.definitions:
                return None
            if key in seen:
                return set()    # (a loop: the web's other definitions say)
            statements = self.definitions[key]
            if not statements:
                return None     # (a parameter, a callee's result)
            found = set()
            for statement in statements:
                each = self.devices(self.def_value(statement), places, seen | {key})
                if each is None:
                    return None
                found |= each
            return found or None
        if not isinstance(node, ir.Op):
            return None
        found = unit(node)
        if found is not None:
            return set(unit_run(found[0])) or None
        first = unit_clear(node)
        if first is not None:
            return {first}
        carrying = [arg for arg in node.args if self.carries(arg, places)]
        return self.devices(carrying[0], places, seen) if len(carrying) == 1 else None

    @staticmethod
    def def_value(statement):
        """The place a definition gives its web: its value, a string move's destination (its end is in the same
        device: the move does not leave it, device_address_of checks the place it starts at)."""
        return statement.args[2] if string_move(statement) else statement.value

    def narrow(self, node):
        """True where 'node' is a value of 16 bits or fewer (a link, a low byte)."""
        node = unwrap(node) if not (isinstance(node, ir.Op) and node.name == "zext") else node
        if isinstance(node, ir.Const):
            return node.value < 0x10000
        if isinstance(node, ir.Op) and node.name == "zext":
            return node.args[0].bits <= 16
        if isinstance(node, ir.Load):
            return node.bits <= 16
        return False

    def carries(self, node, places):
        """True where 'node' reads a value of 'places' or is a device's address (but in a place's low byte, which is
        a number: low_bits)."""
        if isinstance(node, (ir.Reg, ir.Temp)):
            return self.key(node) in places
        if isinstance(node, ir.Const):
            return node.bits == 32 and device_of(node.value & 0xFFFFFFFF, self.writer.function.name) is not None
        if isinstance(node, ir.Load) and self.device_field(node) is not None:
            return True
        if isinstance(node, ir.Op) and node.name in ("trunc", "fits") and node.bits <= low_bits():
            return False    # (a place's low bits are its address's: a number)
        return any(self.carries(part, places) for part in children(node))

    def choose(self):
        """The webs and temporaries that hold a place: grown from the ones every definition of which is a place (a
        device's address, a unit's place, or one of them moved: the web itself, p += 8, counts as one), then
        shrunk until each one left is defined as places only and read only where a place is. A parameter
        (emitter.place_params) or a call's result (emitter.place_results) is a definition of a place, and a call's
        argument or the function's result of those a read where a place is: the emitter's assumptions, which
        choose_all checks against every function."""
        writer, variables = self.writer, self.writer.vars
        params = getattr(writer.emitter, "place_params", set())
        results = getattr(writer.emitter, "place_results", set())
        entries = {variables.webs.find(("entry", index)): (writer.entry, index) in params for index in range(64)
                   if ("entry", index) in variables.webs.parent}
        definitions, opaque = {}, set()
        for root, assumed in entries.items():
            (definitions.setdefault(root, []) if assumed else opaque.add(root))
        for statement in self.statements():
            if isinstance(statement, ir.SetTemp):
                definitions.setdefault(("temp", statement.temp.name), []).append(statement)
                continue
            for index in variables.statement_defs(statement):
                definition = variables.defined.get((id(statement), index))
                if definition is None:
                    continue
                root = variables.webs.find(definition)
                if isinstance(statement, ir.SetReg) and statement.index == index:
                    definitions.setdefault(root, []).append(statement)
                elif string_move(statement) and upward(statement) and index == MOVE_END:
                    definitions.setdefault(root, []).append(statement)    # (the end of a move into a device)
                elif memory.DEVICE_MOVES and device_moves.source_end(self, statement, index) is not None:
                    # (the end past a move's source, a place: memory.DEVICE_MOVES)
                    definitions.setdefault(root, []).append(device_moves.source_end(self, statement, index))
                elif isinstance(statement, ir.Call) and (self.callee(statement), index) in results:
                    definitions.setdefault(root, [])    # (a callee's place)
                else:
                    opaque.add(root)
        # (read by a call, an effect, the function's end: a place only where the emitter takes it as one)
        self.handed = set()     # (statement id, register) of those reads
        for (statement_id, index), reaching in variables.implicit.items():
            if not reaching or not variables.really_reads(variables.statement_of(statement_id), index):
                continue
            statement = variables.statement_of(statement_id)
            if isinstance(statement, (ir.Call, ir.TailCall)) and (self.callee(statement), index) in params \
                    or isinstance(statement, ir.Return) and (writer.entry, index) in results:
                self.handed.add((statement_id, index))
                continue
            opaque |= {variables.webs.find(definition) for definition in reaching}
        for root in opaque:
            definitions.pop(root, None)
        self.definitions = definitions
        places, grown = set(), True
        while grown:
            grown = False
            for key, statements in definitions.items():
                self.candidates = places | {key}
                if key not in places and all(self.leaves(self.def_value(statement), places | {key}) is not None
                                             for statement in statements):
                    # (a parameter, a callee's result: no statement, a place by the assumptions)
                    places.add(key)
                    grown = True
        while True:
            self.candidates = places
            carried, failed = set(), set()
            for statement_id, index in self.handed:
                reaching = variables.implicit[(statement_id, index)]
                if any(variables.webs.find(definition) not in places for definition in reaching):
                    failed |= {variables.webs.find(definition) for definition in reaching}
            for key in places:
                for statement in definitions[key]:
                    found = self.leaves(self.def_value(statement), places)
                    if found is None:
                        failed.add(key)
                    else:
                        carried |= {id(node) for node in found}
            for statement in self.statements():
                for _access, address in self.accesses(statement):
                    found = self.leaves(address, places)
                    if found is not None:
                        carried |= {id(node) for node in found}
            for statement in self.statements():
                for expression in ir.statement_expressions(statement):
                    for node in ir.walk(expression):
                        if isinstance(node, ir.Op) and node.name in ("trunc", "fits") and node.bits <= low_bits():
                            # (its low byte or half: the offset's, the address's; worked on by what keeps low bits low)
                            carried |= {id(read) for read in low_reads(node.args[0])}
                        if isinstance(node, (ir.Reg, ir.Temp)) and id(node) not in carried and self.key(node) in places:
                            failed.add(self.key(node))
            failed &= places
            if not failed:
                break
            places -= failed
        # (only the ones that lead to an access of a device: read by one, or by the definition of one that does)
        self.candidates = places
        reached = set()
        for statement in self.statements():
            for _access, address in self.accesses(statement):
                reached |= {self.key(node) for node in self.leaves(address, places) or []} - {None}
        for statement_id, index in self.handed:
            reached |= {variables.webs.find(definition) for definition in variables.implicit[(statement_id, index)]}
        changed = True
        while changed:
            changed = False
            for key in list(reached):
                for statement in definitions.get(key, ()):
                    for node in self.leaves(self.def_value(statement), places) or []:
                        if self.key(node) is not None and self.key(node) not in reached:
                            reached.add(self.key(node))
                            changed = True
        self.places = places & reached
        self.candidates = self.places

    def check_fields(self):
        """Stops where a value of memory.DEVICE_FIELDS is read where no place is, or a store into one of its fields
        stores what is no place: the C keeps places there."""
        if not memory.DEVICE_FIELDS:
            return
        carried = set()
        for statement in self.statements():
            for _access, address in self.accesses(statement):
                carried |= {id(node) for node in self.leaves(address, self.places) or []}
            if self.defined(statement) in self.places or self.move_end(statement):
                carried |= {id(node) for node in self.leaves(self.def_value(statement), self.places) or []}
        name = self.writer.function.name
        for statement in self.statements():
            if isinstance(statement, ir.Store) and self.device_field(statement, statement) is not None \
                    and self.leaves(statement.value, self.places) is None:
                raise SystemExit(f"DEVICE_FIELDS: {name} stores what is no device's place into "
                                 f"{self.device_field(statement, statement)}")
            for expression in ir.statement_expressions(statement):
                for node in ir.walk(expression):
                    if isinstance(node, ir.Load) and id(node) not in carried:
                        entry = self.device_field(node, statement)
                        if entry is not None:
                            raise SystemExit(f"DEVICE_FIELDS: {name} reads {entry} where no device's place is")

    def callee(self, statement):
        """The entry a call or tail call goes to, or None (through a slot, a table)."""
        if isinstance(statement, ir.Call) and statement.slot is not None or statement.target is None:
            return None
        return self.writer.emitter.resolve(statement.target & 0xFFFFFF, getattr(statement, "entry", None))[0]

    def holds_entry(self, index):
        """True where the parameter in register 'index' holds a place here."""
        root = ("entry", index)
        return root in self.writer.vars.webs.parent and self.writer.vars.webs.find(root) in self.places

    def handed_place(self, statement, index):
        """True where the read of register 'index' at the call, tail call or end 'statement' is of a place (the
        global's, where it holds one: CONTEXT_PLACES)."""
        if (self.writer.entry, id(statement), index) in getattr(self.writer.emitter, "global_place_hands", ()):
            return True
        reaching = self.writer.vars.implicit.get((id(statement), index))
        return bool(reaching) and all(self.writer.vars.webs.find(definition) in self.places for definition in reaching)

    # ---- C ----

    def holds(self, statement):
        """True where 'statement' defines a web or temporary that holds a place, or writes a place into a global
        (CONTEXT_PLACES)."""
        if (self.writer.entry, id(statement)) in getattr(self.writer.emitter, "global_place_writes", ()):
            return True
        return bool(self.places) and self.defined(statement) in self.places

    def move_end(self, statement):
        """True where the string move 'statement' leaves the end of its destination, a place, in a web that holds one."""
        if not (self.places and string_move(statement) and upward(statement)):
            return False
        definition = self.writer.vars.defined.get((id(statement), MOVE_END))
        return definition is not None and self.writer.vars.webs.find(definition) in self.places

    def move_place(self, dest):
        """C for a string move's destination 'dest' where it is a place of a device (the helper takes it: _at),
        else None."""
        if not (memory.DEVICE_PLACES and memory.DEVICES):
            return None
        return self.text(dest)

    def text(self, node):
        """C for the place 'node' of a device, or None where it is none the C keeps."""
        if self.leaves(node, self.places) is None:
            return None
        return self.place(node)

    def number(self, node):
        """A number in a place: in parentheses where it binds looser than a sum's terms."""
        value = self.writer.printer.any(node)
        return value.text if value.prec > cprint.ADD else f"({value.text})"

    def place(self, node):
        node = unwrap(node)
        if isinstance(node, (ir.Reg, ir.Temp, ir.Load)):
            return self.writer.printer.any(node).text    # (a Load: of a field that holds a place, DEVICE_FIELDS)
        if isinstance(node, ir.Const):
            address = node.value & 0xFFFFFFFF
            name = self.writer.emitter.memory.device(address & 0xFFFFFF)
            if name is not None:
                return f"{memory.DEVICE_REGISTER_PLACE}({name})"
            device, offset = device_of(address)
            device_scopes.note(device, self.writer.function.name)    # (memory.DEVICE_SCOPES' guard)
            return f"DEVICE_PLACE({device}, {cprint.literal(offset, 32)})"
        found = unit(node)
        if found is not None:
            first, number, rest = found
            offset = " | ".join(self.number(term) for term in rest) if rest else "0u"
            return f"DEVICE_PLACE({first} + {self.number(number)}, {offset})"
        if node.name == "add":
            carrying = next(arg for arg in node.args if self.carries(arg, self.places))
            others = [arg for arg in node.args if arg is not carrying]
            text = self.inner(carrying)
            for arg in others:
                if isinstance(arg, ir.Const) and arg.value & 0x80000000:
                    # (a step back: checked_address - 2u, not + 0xFFFFFFFEu)
                    text += f" - {cprint.literal(-arg.value & 0xFFFFFFFF, 32)}"
                else:
                    text += f" + {self.number(arg)}"
            return text
        if node.name == "sub":
            return f"{self.inner(node.args[0])} - {self.number(node.args[1])}"
        if kept_high(node):
            mask = cprint.inverted_mask(node.args[1].value, 32) or self.number(node.args[1])
            return f"{self.inner(node.args[0])} & {mask}"
        first = unit_clear(node)
        if first is not None:
            return f"PLACE_IN({first}, {self.place(node.args[0])})"
        scoped = device_scopes.or_place(self, node)
        if scoped is not None:    # (a scoped device's address or'd with an offset: memory.DEVICE_SCOPES)
            device_scopes.note(scoped[0], self.writer.function.name)
            return f"DEVICE_PLACE({scoped[0]}, {self.writer.printer.any(scoped[1]).text})"
        paged = self.paged_place(node) if memory.DEVICE_PAGE_PLACES else None
        if paged is not None:
            return paged
        linked = self.linked_place(node) if memory.DEVICE_LINKED_PLACES else None
        if linked is not None:
            return linked
        # (LINKED, IN_PAGE: as the C writes them, over the place)
        return self.writer.printer.any(node).text

    def paged_place(self, node):
        """memory.DEVICE_PAGE_PLACES: C for a place with its low byte replaced, (kept & ~0xFFu) | low, where every
        place 'kept' may be is in one device and one 256-byte page of it: DEVICE_PLACE(DEVICE, page | low), the same
        number; None for any other."""
        if not (isinstance(node, ir.Op) and node.name == "or" and len(node.args) == 2):
            return None
        for kept, low in (node.args, node.args[::-1]):
            kept = unwrap(kept)
            if isinstance(kept, ir.Op) and kept.name == "and" and kept.args[1] == ir.Const(0xFFFFFF00, 32) \
                    and cprint.fits8(low) and not self.carries(low, self.places):
                pages = self.pages(kept.args[0])
                if pages is None or len(pages) != 1:
                    return None
                (device, page), = pages
                self.writer.emitter.device_page_places_used = True
                if isinstance(unwrap(low), ir.Const):
                    # (a constant byte: the place's address, register_place(NAME) where it is a register's)
                    start = next(start for start, _, name in memory.DEVICES if name == device)
                    return self.place(ir.Const((start & 0xFFFF0000) | page | unwrap(low).value, 32))
                number = self.number(low)
                return f"DEVICE_PLACE({device}, {cprint.literal(page, 32)} | {number})" if page else \
                    f"DEVICE_PLACE({device}, {self.writer.printer.any(low).text})"
        return None

    def linked_place(self, node):
        """memory.DEVICE_LINKED_PLACES: C for a place with its low halfword replaced, (kept & 0xFFFF0000) | offset,
        offset a number of 16 bits: PLACE_AT(kept, offset), the same number; None for any other."""
        if not (isinstance(node, ir.Op) and node.name == "or" and len(node.args) == 2):
            return None
        for kept, offset in (node.args, node.args[::-1]):
            kept = unwrap(kept)
            if isinstance(kept, ir.Op) and kept.name == "and" and kept.args[1] == ir.Const(0xFFFF0000, 32) \
                    and cprint.fits16(offset) and not self.carries(offset, self.places):
                self.writer.emitter.device_linked_places_used = True
                return f"PLACE_AT({self.inner(kept.args[0])}, {self.writer.printer.any(offset).text})"
        return None

    def pages(self, node, seen=frozenset()):
        """The (device, 256-byte page of its offsets) the place 'node' may be in, from this function's code: a
        constant's, the same with its low byte replaced, a web's from all of its definitions; None where it does not
        say (a parameter, a call's result, a sum)."""
        node = unwrap(node)
        if isinstance(node, ir.Const):
            found = device_of(node.value & 0xFFFFFFFF, self.writer.function.name)
            return {(found[0], found[1] & 0xFF00)} if found is not None else None
        if isinstance(node, (ir.Reg, ir.Temp)):
            key = self.key(node)
            if key not in self.places or key not in self.definitions:
                return None
            if key in seen:
                return set()    # (a loop: the web's other definitions say)
            statements = self.definitions[key]
            if not statements or any(string_move(statement) for statement in statements):
                return None     # (a parameter, a callee's result; a move's end)
            found = set()
            for statement in statements:
                each = self.pages(statement.value, seen | {key})
                if each is None:
                    return None
                found |= each
            return found or None
        if isinstance(node, ir.Op) and node.name == "or" and len(node.args) == 2:
            for kept, low in (node.args, node.args[::-1]):
                kept = unwrap(kept)
                if isinstance(kept, ir.Op) and kept.name == "and" and kept.args[1] == ir.Const(0xFFFFFF00, 32) \
                        and cprint.fits8(low) and not self.carries(low, self.places):
                    return self.pages(kept.args[0], seen)
        return None

    def inner(self, node):
        """The place 'node' as the left of a sum: a sum or a call as it is, anything else in parentheses."""
        text = self.place(node)
        bare = SIMPLE.match(text) or all(mark not in text for mark in ("|", "&", "^", "<", ">", "?"))
        return text if bare else f"({text})"


def choose_all(emitter, writers, opened):
    """The parameters and results that hold a place (emitter.place_params, emitter.place_results: (entry,
    register)), and each function's places with them: from all of them, less the ones a function or a call does
    not keep as a place, until none is left to take away. A function some caller of which the C does not have
    ('opened': the code table's, the tasks', the interrupts') takes and hands back addresses."""
    emitter.place_params, emitter.place_results = set(), set()
    emitter.global_place_writes, emitter.global_place_hands = set(), set()
    if memory.CONTEXT_PLACES and not (memory.DEVICE_PLACES and memory.DEVICES):
        raise SystemExit("CONTEXT_PLACES: a global holds a device's place only with DEVICE_PLACES and DEVICES")
    if not (memory.DEVICE_PLACES and memory.DEVICES):
        return
    check_devices()
    found = [GlobalPlaces(emitter, writers, opened, register) for register in sorted(memory.CONTEXT_PLACES)]
    calls = {}      # callee -> [(caller's writer, statement)]
    for writer in writers.values():
        for block in writer.function.blocks.values():
            for statement in block.statements + ([block.end] if block.end is not None else []):
                if isinstance(statement, (ir.Call, ir.TailCall)):
                    target = writer.device_places.callee(statement)
                    if target is not None:
                        calls.setdefault(target, []).append((writer, statement))
    # (the functions that reach a device themselves, and the ones that call those: the parameters of both and the
    # results of the first may hold a place)
    reaching = {entry for entry, writer in writers.items()
                if any(writer.device_places.accesses(statement) for statement in writer.device_places.statements())}
    passing = reaching | {caller.entry for entry in reaching for caller, _statement in calls.get(entry, ())}
    for entry in passing - set(opened):
        writer = writers[entry]
        emitter.place_params |= {(entry, value[1]) for value in writer.params if value[0] == "r"}
        if entry in reaching:
            emitter.place_results |= {(entry, value[1]) for value in writer.results if value[0] == "r"}
    changed = {entry for entry, _index in emitter.place_params | emitter.place_results}
    while True:
        # (again where an assumption changed: the function's own, or those of a function it calls)
        again = set(changed) | {caller.entry for entry in changed for caller, _statement in calls.get(entry, ())}
        for entry in again:
            writers[entry].device_places = Places(writers[entry])
        params, results, read = set(), set(), {}
        for entry, index in emitter.place_params:
            places = writers[entry].device_places
            if places.holds_entry(index) and all(writer.device_places.handed_place(statement, index)
                                                 for writer, statement in calls.get(entry, ())):
                params.add((entry, index))
        for entry, index in emitter.place_results:
            writer = writers[entry]
            ends = [block.end for block in writer.function.blocks.values() if isinstance(block.end, ir.Return)]
            if not all(writer.device_places.handed_place(end, index) for end in ends) \
                    or any(isinstance(block.end, ir.TailCall) for block in writer.function.blocks.values()):
                continue    # (a tail call's: the result of the function it goes on in)
            kept = True
            for caller, statement in calls.get(entry, ()):
                definition = caller.vars.defined.get((id(statement), index))
                if caller.entry not in read:
                    read[caller.entry] = caller.vars.read_definitions()
                if definition is not None and caller.vars.webs.find(definition) not in caller.device_places.places \
                        and definition in read[caller.entry] \
                        and (caller.entry, id(statement)) not in emitter.global_place_writes:
                    kept = False
            if kept and any(writer.device_places.handed_place(end, index) for end in ends):
                results.add((entry, index))
        if params == emitter.place_params and results == emitter.place_results:
            for writer in writers.values():
                writer.device_places.check_fields()
            for each in found:
                each.check()
            return
        changed = {entry for entry, _index in (params ^ emitter.place_params) | (results ^ emitter.place_results)}
        emitter.place_params, emitter.place_results = params, results


OTHER = "other"     # (a value no device's address: a number the code works out, a link, what comes from outside)


class GlobalPlaces(context_constants.Values):
    """Where a context register's global may hold a device's place (memory.CONTEXT_PLACES): forward over each function
    as the C has it (context_constants.Values), the set of what it may hold, the numbers written into it and OTHER for
    anything else (a set of more than eight is any value). A write of it, a number or a callee's way back, that leaves
    devices' addresses only is a place (emitter.global_place_writes: SetReg, Call); a call that takes it where it holds
    those only hands a place (emitter.global_place_hands). check(), once choose_all is done: every read that may see a
    device's address is such a call to a parameter that holds a place, a call where the register is the global too, or
    what only takes it on (the function's end, a tail call, a task's switch)."""
    unknown = frozenset({OTHER})

    @staticmethod
    def meet(a, b):
        if a is None:
            return b
        if b is None:
            return a
        found = a | b
        return frozenset({OTHER}) if len(found) > 8 else found

    def __init__(self, emitter, writers, opened, register):
        if register not in emitter.context:
            raise SystemExit(f"CONTEXT_PLACES: R{register} is no register the whole program shares")
        super().__init__(emitter, writers, opened, register)
        for _ in range(1000):
            if not any([self.run(entry) for entry in writers]):
                break
        else:
            raise SystemExit(f"CONTEXT_PLACES: R{register}'s values do not settle")
        self.reads = []     # (writer, statement, node or None for the call's or the end's, what it may hold)
        self.handbacks = []     # (writer, call) whose callee hands a place back into the global
        for entry, writer in writers.items():
            if register not in writer.context:
                continue
            for label, value in self.before.get(entry, {}).items():
                block = writer.function.blocks[label]
                for statement in block.statements + ([block.end] if block.end is not None else []):
                    held = value or frozenset()
                    if any(self.device(each) for each in held):
                        for expression in ir.statement_expressions(statement):
                            for node in ir.walk(expression):
                                if isinstance(node, ir.Reg) and node.index == register and self.global_read(writer, node):
                                    self.reads.append((writer, statement, node, held))
                        if (id(statement), register) in writer.vars.implicit \
                                and writer.vars.really_reads(statement, register):
                            self.reads.append((writer, statement, None, held))
                            if isinstance(statement, (ir.Call, ir.TailCall)) and self.places(held):
                                emitter.global_place_hands.add((entry, id(statement), register))
                    if statement is block.end:
                        continue
                    after = self.step(writer, statement, value)
                    written = isinstance(statement, ir.SetReg) and self.global_write(writer, statement) \
                        or isinstance(statement, ir.Call) and self.target(writer, statement) is not None \
                        and ("r", register) in self.writers[self.target(writer, statement)].results
                    if written and self.places(after):
                        if isinstance(statement, ir.SetReg) and not isinstance(unwrap(statement.value), ir.Const):
                            raise SystemExit(f"CONTEXT_PLACES: {writer.function.name} works out a device's place in "
                                             f"R{register}'s global")
                        emitter.global_place_writes.add((entry, id(statement)))
                        if isinstance(statement, ir.Call):
                            self.handbacks.append((writer, statement))
                    value = after

    @staticmethod
    def device(value):
        return isinstance(value, int) and device_of(value) is not None

    def places(self, held):
        """True where 'held' is devices' addresses only."""
        return bool(held) and all(self.device(each) for each in held)

    def step(self, writer, statement, value):
        if isinstance(statement, ir.SetReg) and statement.index == self.register:
            found = set()
            for each in value or {OTHER}:
                number = context_constants.evaluate(statement.value, self.register,
                                                    each if isinstance(each, int) else None)
                found.add(number if number is not None else OTHER)
            return self.meet(frozenset(found), frozenset())
        if isinstance(statement, ir.Call):
            return self.after_call(writer, statement, value)
        if isinstance(statement, ir.Effect) and self.register in writer.vars.statement_defs(statement):
            return frozenset({OTHER})
        return value

    def after_call(self, writer, statement, value):
        target = self.target(writer, statement)
        if target is None:
            return frozenset({OTHER}) if self.register in writer.context else value
        if target not in self.changing:
            return value
        return self.exit.get(target)

    def start(self, entry):
        if entry in self.opened or not self.callers.get(entry):
            return frozenset({OTHER})
        found = None
        for caller, statement in self.callers[entry]:
            found = self.meet(found, self.passed.get((caller, id(statement))))
        return found

    def check(self):
        """Stops where a read of the global that may see a device's place is none that takes one."""
        for writer, statement in self.handbacks:
            target = self.target(writer, statement)
            if (target, self.register) not in self.emitter.place_results:
                raise SystemExit(f"CONTEXT_PLACES: {writer.function.name}: {self.writers[target].function.name} "
                                 f"hands back into R{self.register}'s global a device's address it keeps as no place")
        for writer, statement, node, held in self.reads:
            name = writer.function.name
            if node is not None:
                raise SystemExit(f"CONTEXT_PLACES: {name} reads R{self.register}'s global where it may hold a "
                                 "device's place")
            if not isinstance(statement, (ir.Call, ir.TailCall)):
                continue    # (the function's end, an effect: the register taken on)
            target = self.target(writer, statement)
            if target is None:
                raise SystemExit(f"CONTEXT_PLACES: {name} calls through a slot where R{self.register}'s global may "
                                 "hold a device's place")
            callee = self.writers[target]
            if self.register in callee.context:
                continue    # (the global there too: its reads are checked there)
            if not self.places(held) or (target, self.register) not in self.emitter.place_params:
                raise SystemExit(f"CONTEXT_PLACES: {name} hands R{self.register}'s global, which may hold a device's "
                                 f"place, to {callee.function.name}, which takes no place there")
