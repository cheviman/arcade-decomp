"""The places of the board's devices the C keeps (memory.DEVICE_PLACES): a variable that holds a place in a device
holds the device's number and the place's offset in it, DEVICE_PLACE(DEVICE, offset), not the bus's address, and
reads and writes the device through device_read8_at(place), device_write32_at(place, value)...; where each device is
on the bus is the projection's alone (board_device_windows). A register symbols.txt names is register_place(NAME).

A web of a function's own (variables.py) or a temporary holds a place when every definition of it is one and every
read of it is the place of an access of a device or of a definition of another such web:
  - a constant address in one of memory.DEVICES: DEVICE_PLACE(DEVICE, offset), or register_place(NAME);
  - a device's place in the unit a number picks (memory.DEVICE_UNITS: the screen's palette, (number << 19) |
    (number >> 13) | 0x600000, a rotate of 0 or 1): DEVICE_PLACE(PALETTE_1 + number, offset);
  - another such web or temporary plus or minus a number;
  - one with the low halfword or byte replaced (LINKED(place, link), IN_PAGE(place, low)): the device's offsets
    are its low halfword, so a place's page is its device.
A read of its low byte is a number (every device starts on a 256-byte boundary: the address's low byte too).
Across functions (choose_all): a parameter holds a place when every call passes one and the function keeps it as
one, a result when every way back hands one and every caller that reads it keeps it as one; a function the C does
not have every call of (the code table's, the tasks', the interrupts'), and any other read by a call, an effect or
the function's end, keep the address. A device's offsets fit in 16 bits: a place is (device << 16) | offset."""
from v60 import ir

from . import cprint
from . import memory

WRAPPERS = ("zext", "fits", "trunc")


def device_of(value):
    """(name, offset) of the device of memory.DEVICES the bus address 'value' is in, or None: the offset is the low
    half of the address, the device lying in one 64 KB page (check_devices)."""
    for start, size, name in memory.DEVICES:
        if start <= value < start + size:
            return name, value & 0xFFFF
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
        """The places of the accesses of a device in 'statement': (access node, its address)."""
        fields = self.writer.fields
        found = []
        if isinstance(statement, ir.Store) and id(statement) in fields and fields[id(statement)][0] == "io":
            found.append((statement, fields[id(statement)][2]))
        for expression in ir.statement_expressions(statement):
            for node in ir.walk(expression):
                if isinstance(node, ir.Load) and id(node) in fields and fields[id(node)][0] == "io":
                    found.append((node, fields[id(node)][2]))
        return found

    def leaves(self, node, places):
        """The reads of 'places' the place 'node' is made of (the ones that carry it), or None where 'node' is no
        place with these."""
        node = unwrap(node)
        if isinstance(node, (ir.Reg, ir.Temp)):
            return [node] if self.key(node) in places else None
        if isinstance(node, ir.Const):
            return [] if device_of(node.value & 0xFFFFFFFF) is not None else None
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
        if node.name == "or" and len(node.args) == 2:
            # (the page of a place, its low halfword or byte replaced: LINKED, IN_PAGE)
            for kept, low in (node.args, node.args[::-1]):
                kept = unwrap(kept)
                if isinstance(kept, ir.Op) and kept.name == "and" and isinstance(kept.args[1], ir.Const) \
                        and kept.args[1].value & 0xFFFF0000 == 0xFFFF0000 and not self.carries(low, places) \
                        and self.narrow(low):
                    return self.leaves(kept.args[0], places)
        return None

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
            return node.bits == 32 and device_of(node.value & 0xFFFFFFFF) is not None
        if isinstance(node, ir.Op) and node.name in ("trunc", "fits") and node.bits <= low_bits() \
                and isinstance(node.args[0], (ir.Reg, ir.Temp)):
            return False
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
                if key not in places and all(self.leaves(statement.value, places | {key}) is not None
                                             for statement in statements):
                    # (a parameter, a callee's result: no statement, a place by the assumptions)
                    places.add(key)
                    grown = True
        while True:
            carried, failed = set(), set()
            for statement_id, index in self.handed:
                reaching = variables.implicit[(statement_id, index)]
                if any(variables.webs.find(definition) not in places for definition in reaching):
                    failed |= {variables.webs.find(definition) for definition in reaching}
            for key in places:
                for statement in definitions[key]:
                    found = self.leaves(statement.value, places)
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
                        if isinstance(node, ir.Op) and node.name in ("trunc", "fits") and node.bits <= low_bits() \
                                and isinstance(node.args[0], (ir.Reg, ir.Temp)):
                            carried.add(id(node.args[0]))    # (its low byte: the offset's, the address's)
                        if isinstance(node, (ir.Reg, ir.Temp)) and id(node) not in carried and self.key(node) in places:
                            failed.add(self.key(node))
            failed &= places
            if not failed:
                break
            places -= failed
        # (only the ones that lead to an access of a device: read by one, or by the definition of one that does)
        reached = set()
        for statement in self.statements():
            for _access, address in self.accesses(statement):
                reached |= {self.key(node) for node in self.leaves(address, places) or []}
        for statement_id, index in self.handed:
            reached |= {variables.webs.find(definition) for definition in variables.implicit[(statement_id, index)]}
        changed = True
        while changed:
            changed = False
            for key in list(reached):
                for statement in definitions.get(key, ()):
                    for node in self.leaves(statement.value, places) or []:
                        if self.key(node) not in reached:
                            reached.add(self.key(node))
                            changed = True
        self.places = places & reached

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
        """True where the read of register 'index' at the call, tail call or end 'statement' is of a place."""
        reaching = self.writer.vars.implicit.get((id(statement), index))
        return bool(reaching) and all(self.writer.vars.webs.find(definition) in self.places for definition in reaching)

    # ---- C ----

    def holds(self, statement):
        """True where 'statement' defines a web or temporary that holds a place."""
        return bool(self.places) and self.defined(statement) in self.places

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
        if isinstance(node, (ir.Reg, ir.Temp)):
            return self.writer.printer.any(node).text
        if isinstance(node, ir.Const):
            address = node.value & 0xFFFFFFFF
            name = self.writer.emitter.memory.device(address & 0xFFFFFF)
            if name is not None:
                return f"{memory.DEVICE_REGISTER_PLACE}({name})"
            device, offset = device_of(address)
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
        # (LINKED, IN_PAGE: as the C writes them, over the place)
        return self.writer.printer.any(node).text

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
    if not (memory.DEVICE_PLACES and memory.DEVICES):
        return
    check_devices()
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
                        and definition in read[caller.entry]:
                    kept = False
            if kept and any(writer.device_places.handed_place(end, index) for end in ends):
                results.add((entry, index))
        if params == emitter.place_params and results == emitter.place_results:
            return
        changed = {entry for entry, _index in (params ^ emitter.place_params) | (results ^ emitter.place_results)}
        emitter.place_params, emitter.place_results = params, results
