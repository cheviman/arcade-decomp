"""
Name:        cell_params.py
Description: the colour a caller hands a function of the text layer's cells as the chip's attribute byte, passed as the
             colour itself (memory.CELL_PARAMETERS)
Version:     0.1.0
Created:     17-12-2026
Modified:    17-12-2026
Author:      Sebastian Toyos

memory.CELL_PARAMETERS (step 9, t9d): a function of memory.TEXT_CELL_CALLS that its callers hand the colour of the cells
it writes in a register, as the chip's attribute byte (the cell's high byte: the colour above the character's ninth
bit). OutRunners' test_mode_draw_number takes it in R1's low byte ("colour") and makes '0' of it, (colour << 8) | 0x30;
test_mode_draw_count takes two in R1's two low bytes ("colours"): the S's in the low one, which it writes in a cell
itself, and the digits' in the second, which it hands on to test_mode_draw_number.
A third kind, "attribute", names a register that is no parameter, in which the function makes its attribute bytes of
its own (test_mode_draw_texts: a text's colour code, ~code << 8): the byte shifted into the high byte gives the colour,
which the C keeps in a variable of its own (text_cells.py's Held), and the character's ninth bit, as the definition's
two lines: colour = (uint8_t)~character >> 1; character = ((uint8_t)~character & 0x1u) << 8. The register's start
value (0 in the C, a local) holds no colour: the colour variable starts at 0 too.

The C passes the colour itself, not the attribute byte: each caller's constant is printed halved, byte by byte (0x64:
0x32, 0x646A: 0x3235), which takes the ninth bit (bit 0 of each byte) out, so every such bit must be 0; in the function
the attribute byte shifted into the cell's high byte is the parameter's colour and no character bit (text_cells.py's
Splitter: '0' is 0x30 in the parameter's colour), and a cell made of a "colours" parameter's bytes (the value's low
byte a character, its second byte the parameter's low one) is the layer's call with the value's two bytes. The halving
commutes with what the function does to the bytes (shifts by whole bytes, a byte swap, an or of a constant into a byte
the parameter leaves 0): a byte of a "colours" parameter handed on in a "colour" one is the colour already.

Each stops the decompile: an option of another shape, or a function that is no function of TEXT_CELL_CALLS' (before the
C); a call of a function of the option whose register is defined by anything but a constant, the caller's own parameter
of the same kind, or (to a "colour" one) a byte of the caller's "colours" parameter; such a constant with a ninth bit
set or wider than its bytes, or read by anything but such calls; in the function, the parameter read otherwise than as
the rule takes it (a "colour" one shifted once into a cell's high byte, its variable not written; a "colours" one only
through values that end in a cell the rule takes or in a "colour" parameter); after the C, a function of the option
none of whose parameters the rule took, or that no call handed a colour; an "attribute" register's byte put into a
cell's value itself (no variable to keep its colour in)."""
import re

from v60 import ir

from . import memory

KINDS = ("colour", "colours", "attribute", "cell")    # ("cell": the cells' word of character 0, step 9 t9f's cell_bytes.py)
taken = set()      # (function, register) whose parameter the function's rule took (decompile.py's guard)
quiet = set()      # ids of a "colour" parameter's shift into its own variable (colour <<= 8): printed as nothing
called = set()     # functions of the option a call of which was checked


def refuse(writer, text):
    raise SystemExit(f"CELL_PARAMETERS: {writer.function.name}: {text}")


class ParamColour:
    """The colour a "colour" parameter holds: the C variable that is the parameter."""

    def __init__(self, register, name):
        self.register = register
        self.name = name

    def __eq__(self, other):
        return isinstance(other, ParamColour) and (self.register, self.name) == (other.register, other.name)

    def __hash__(self):
        return hash(("cell parameter", self.register, self.name))

    def __repr__(self):
        return f"ParamColour({self.register}, {self.name!r})"


def kind_of(function, register):
    return memory.CELL_PARAMETERS.get(function, {}).get(register)


def is_colour(colour):
    return isinstance(colour, ParamColour)


def unwrap(node):
    while isinstance(node, ir.Op) and node.name in ("zext", "fits", "trunc") and node.args[0].bits >= 16:
        node = node.args[0]
    return node


# ---- the function: a "colour" parameter's attribute byte in a cell's high byte ----

def shifted(splitter, node):
    """(character, colour, bound) of a "colour" parameter's byte shifted into a cell's high byte ((uint8_t)colour << 8):
    no character bit, the parameter's colour; None for any other shift."""
    from . import draw_calls
    writer = splitter.writer
    if len(node.args) != 2 or not isinstance(node.args[1], ir.Const) or node.args[1].value != 8:
        return None
    inner = node.args[0]
    while isinstance(inner, ir.Op) and inner.name == "zext":
        inner = inner.args[0]
    # (the byte itself, or a halfword of it whose high byte a 16-bit shift's result leaves out: colour_line's)
    if not (isinstance(inner, ir.Op) and inner.name in ("trunc", "fits") and isinstance(inner.args[0], ir.Reg)
            and (inner.bits == 8 or inner.bits == 16 and node.bits == 16)):
        return None
    register = inner.args[0]
    if kind_of(writer.function.name, register.index) != "colour":
        return None
    if set(draw_calls.definitions(writer, register)) != {("entry", register.index)}:
        refuse(writer, f"a colour parameter's register (R{register.index}) read where another value may reach it")
    own = splitter.within[-1] if splitter.within else None
    if not (isinstance(own, ir.SetReg) and own.index == register.index and unwrap(own.value) is node):
        own = None    # (no shift of the parameter into its own variable)
    check_parameter(writer, register, own)
    taken.add((writer.function.name, register.index))
    return ir.Const(0, 16), ParamColour(register.index, writer.vars.use_name(register)), 0


def made_attribute(splitter, node):
    """(character, colour, bound) of an attribute byte an "attribute" register's own value gives, shifted into a cell's
    high byte (test_mode_draw_texts' (uint8_t)~character << 8, a text's colour code): a Held colour whose variable the
    definition sets from the byte (cell_params.attribute_lines); None for any other shift."""
    from . import text_cells
    writer = splitter.writer
    if len(node.args) != 2 or not isinstance(node.args[1], ir.Const) or node.args[1].value != 8:
        return None
    inner = node.args[0]
    while isinstance(inner, ir.Op) and inner.name == "zext":
        inner = inner.args[0]
    from . import cell_bytes    # (a register's character byte split off it is the register's: step 9 t9f)
    registers = {cell_bytes.owner(writer.function.name, each.index) for each in ir.walk(inner) if isinstance(each, ir.Reg)}
    if inner.bits != 8 or len(registers) != 1 \
            or kind_of(writer.function.name, next(iter(registers))) != "attribute":
        return None
    if not splitter.within:
        refuse(writer, "an attribute byte of a register's put into a cell's value itself (no variable to keep its "
                       "colour in)")
    held = text_cells.Held(inner, None, splitter.within[-1])
    splitter.helds.append(held)
    taken.add((writer.function.name, next(iter(registers))))
    return node, held, ((1 << (splitter.shift - 8)) - 1) << 8


def starts_blank(writer, key):
    """True for the start value of an "attribute" register the function does not take (a local: 0 in the C, its colour
    variable 0 too), which a cell's value may hold before the function makes an attribute byte."""
    return isinstance(key, tuple) and key[0] == "entry" and kind_of(writer.function.name, key[1]) == "attribute" \
        and key[1] not in {value[1] for value in writer.params if value[0] == "r"}


def attribute_lines(writer, statement, held, shift):
    """The lines of the definition that makes an "attribute" register's attribute byte (character = byte << 8): the
    colour into its variable, then the character's high bits, both of the byte the register held."""
    from . import text_cells
    byte = writer.expr(held.load)
    if not byte.startswith("(uint8_t)"):    # (the byte as a byte: ~character is an int with its high bits set)
        byte = f"(uint8_t){byte}" if re.fullmatch(r"[~]?[A-Za-z_]\w*", byte) else f"(uint8_t)({byte})"
    low = shift - 8
    name = writer.register_set(statement.index)
    return [f"{text_cells.held_name(writer, held)} = {byte} >> {low};",
            f"{name} = ({byte} & 0x{(1 << low) - 1:X}u) << 8;"]


def check_parameter(writer, register, own=None):
    """Stops where a "colour" parameter's variable is written in the function or read by anything but 'register' (the
    one shift into a cell's high byte). 'own': the parameter's shift into its own variable (colour_line's colour <<= 8),
    printed as nothing, so that the variable keeps the colour."""
    from . import draw_calls
    key = ("entry", register.index)
    readers = draw_calls.uses_of(writer).get(key, [])
    if len(readers) != 1 or readers[0][1] is not register:
        refuse(writer, f"a colour parameter (R{register.index}) read otherwise than once into a cell's high byte")
    if any(key in definitions for definitions in writer.vars.implicit.values()):
        refuse(writer, f"a colour parameter (R{register.index}) handed on as it is (a call's or the end's)")
    webs = writer.vars.webs
    root = webs.find(key)
    own_key = draw_calls.key_of(writer, own) if own is not None else None
    if any(item not in (key, own_key) and webs.find(item) == root for item in list(webs.parent)):
        refuse(writer, f"a colour parameter (R{register.index}) whose variable the function writes")
    if own is not None:
        quiet.add(id(own))


def or_constant(splitter, constant, character, colour, bound):
    """(character, colour, bound) of a "colour" parameter's cell of no character or-ed with a constant of character bits
    ((colour << 8) | 0x30: '0'), None where the colour is no parameter's."""
    if not is_colour(colour) or bound != 0 or not isinstance(character, ir.Const) or character.value != 0:
        return None
    value = constant.value & 0xFFFF
    if value >> splitter.shift:
        refuse(splitter.writer, f"an or of a colour parameter's cell with 0x{constant.value:X}, of a colour too")
    return ir.Const(value, 16), colour, value


def masks(splitter):
    """A cell read, and-ed with a constant and written back in one block (v = cell[0] & k; cell[0] = v;), v read besides
    only as tested against 0: the layer's mask call (the character's and the colour's bits apart), which says whether
    the cell shows something afterwards (test_mode_colour_line's first half), as text_cells.py's flips."""
    from . import draw_calls
    from . import text_cells
    writer, found = splitter.writer, splitter.found
    found.masks = {}
    if "mask" not in found.entry:
        return
    for block in writer.function.blocks.values():
        for statement in block.statements:
            if not isinstance(statement, ir.Store) or statement.bits != 16 \
                    or not text_cells.is_cell(writer, found.kind, statement):
                continue
            value = unwrap(statement.value)
            sources = draw_calls.sources(writer, value) if isinstance(value, (ir.Reg, ir.Temp)) else []
            if len(sources) != 1 or sources[0][1] is None:
                continue
            assignment = sources[0][1]
            masked = unwrap(assignment.value)
            if not (isinstance(masked, ir.Op) and masked.name == "and" and len(masked.args) == 2):
                continue
            constant = next((unwrap(arg) for arg in masked.args if isinstance(unwrap(arg), ir.Const)), None)
            other = next((arg for arg in masked.args if not isinstance(unwrap(arg), ir.Const)), None)
            if constant is None or other is None or not any(each is assignment for each in block.statements) \
                    or not splitter.same_cell_read(other, statement, block, assignment):
                continue
            if any(draw_calls.key_of(writer, assignment) in definitions
                   for definitions in writer.vars.implicit.values()):
                refuse(writer, "a cell's mask whose value a call or the function's end reads (a parameter, a result)")
            for reader, node in draw_calls.uses_of(writer).get(draw_calls.key_of(writer, assignment), ()):
                if reader is not statement and not text_cells.zero_tests_only(reader, node):
                    refuse(writer, "a cell's mask whose value is read otherwise than tested against 0")
            character, colour = splitter.constant(constant.value)
            found.masks[id(assignment)] = (statement, character.value, colour)
            found.quiet.add(id(statement))


def mask_lines(writer, found, statement):
    """The lines of a mask's assignment (masks()): the layer's mask call into the value's variable."""
    from . import text_cells
    store_statement, character, colour = found.masks[id(statement)]
    stored = text_cells.own_lines(found, writer, store_statement)
    own = text_cells.own_lines(found, writer, statement)
    cell = re.fullmatch(r"(.+?) = (.+);", stored[0].strip()) if len(stored) == 1 else None
    name = re.fullmatch(r"(.+?) = (.+);", own[-1].strip()) if own else None
    if cell is None or name is None:
        refuse(writer, f"a cell's mask printed as {own} and {stored}")
    return own[:-1] + [f"{name.group(1)} = {found.entry['mask']}({text_cells.cell_place(cell.group(1))}, "
                       f"0x{character:X}u, 0x{colour:X}u);"]


def or_store(splitter, statement):
    """The colour of a store of the cell or-ed with a value of no character and a colour parameter's colour (cell[0] |=
    colour: the line's new colour, colour_line's second half), else None."""
    if statement.bits != 16 or "colour_or" not in splitter.found.entry:
        return None
    value = unwrap(statement.value)
    if not (isinstance(value, ir.Op) and value.name == "or" and len(value.args) == 2):
        return None
    block = splitter.block_of(statement)
    read = next((arg for arg in value.args if splitter.same_cell_read(arg, statement, block)), None)
    if read is None:
        return None
    other = next(arg for arg in value.args if arg is not read)
    character, colour, _bound = splitter.split(other)
    if not isinstance(character, ir.Const):    # (a variable: no character bit in any of its definitions)
        from . import draw_calls
        sources = draw_calls.sources(splitter.writer, unwrap(other))
        character = ir.Const(0, 16) if sources and all(
            assignment is not None and id(assignment) in splitter.webs
            and isinstance(splitter.webs[id(assignment)][1], ir.Const) and not splitter.webs[id(assignment)][1].value
            for _key, assignment in sources) else character
    if not is_colour(colour) or not isinstance(character, ir.Const) or character.value:
        refuse(splitter.writer, "a cell or-ed with a value that is no colour parameter's colour alone")
    return colour


# ---- a "colours" parameter's bytes ----

def byte_vector(writer, node, seen=frozenset()):
    """The four bytes of a value, low first: ("k", byte) a constant's (byte None: some constant's), ("p", register, i)
    byte i of a "colours" parameter of the function, None where it is not known."""
    from . import draw_calls
    unknown = [None] * 4
    if isinstance(node, ir.Const):
        return [("k", (node.value >> (8 * i)) & 0xFF) for i in range(4)]
    if isinstance(node, ir.Reg):
        found = None
        for definition in draw_calls.definitions(writer, node):
            if definition == ("entry", node.index) and kind_of(writer.function.name, node.index) == "colours":
                vector = [("p", node.index, i) for i in range(4)]
            else:
                assignment = draw_calls.defining(writer, definition)
                if assignment is None or id(assignment) in seen:
                    return unknown
                vector = byte_vector(writer, assignment.value, seen | {id(assignment)})
            found = vector if found is None else [merged(a, b) for a, b in zip(found, vector)]
        return found or unknown
    if not isinstance(node, ir.Op):
        return unknown
    args = node.args
    if node.name in ("trunc", "fits", "zext"):
        vector = byte_vector(writer, args[0], seen)
        width = min(node.bits, args[0].bits) // 8
        return vector[:width] + [("k", 0)] * (4 - width)
    if node.name in ("shl", "shr") and len(args) == 2 and isinstance(args[1], ir.Const) and args[1].value % 8 == 0 \
            and node.bits == 32:
        vector, by = byte_vector(writer, args[0], seen), args[1].value // 8
        if by >= 4:
            return [("k", 0)] * 4
        return [("k", 0)] * by + vector[:4 - by] if node.name == "shl" else vector[by:] + [("k", 0)] * by
    if node.name == "helper:byte_swap" and node.bits == 32 and len(args) == 1:
        return list(reversed(byte_vector(writer, args[0], seen)))
    if node.name == "or" and len(args) == 2:
        first, second = (byte_vector(writer, arg, seen) for arg in args)
        return [b if a == ("k", 0) else a if b == ("k", 0) else ("k", a[1] | b[1])
                if a is not None and b is not None and a[0] == b[0] == "k" and None not in (a[1], b[1]) else None
                for a, b in zip(first, second)]
    if node.name == "and" and len(args) == 2 and isinstance(args[1], ir.Const):
        vector = byte_vector(writer, args[0], seen)
        mask = args[1].value
        return [byte if (mask >> (8 * i)) & 0xFF == 0xFF else ("k", 0) if not (mask >> (8 * i)) & 0xFF else None
                for i, byte in enumerate(vector)]
    return unknown


def merged(first, second):
    if first == second:
        return first
    if first is not None and second is not None and first[0] == second[0] == "k":
        return ("k", None)
    return None


def byte_cell(writer, statement):
    """(the value's variable, the parameter's register) of a 16-bit store into a cell of a value whose low byte is a
    constant (a character) and whose second byte is a "colours" parameter's low byte (its colour), in a function of the
    option; None for any other."""
    if statement.bits != 16 or "colours" not in memory.CELL_PARAMETERS.get(writer.function.name, {}).values():
        return None
    value = unwrap(statement.value)
    if not isinstance(value, ir.Reg):
        return None
    vector = byte_vector(writer, value)
    if vector[0] is None or vector[0][0] != "k" or vector[1] is None or vector[1][0] != "p" or vector[1][2] != 0:
        return None
    return value, vector[1][1]


def byte_cell_text(writer, node):
    """The character and the colour of a cell byte_cell took: the value's low byte and its second."""
    name = writer.expr(node)
    return f"(uint8_t){name}", f"(uint8_t)({name} >> 8u)"


def check_pairs(writer, stores):
    """Stops where a "colours" parameter is read otherwise than through values that end in the cells 'stores' (ids of
    the stores byte_cell took) or in a "colour" parameter of a call (caller_plan's)."""
    from . import draw_calls
    name = writer.function.name
    for register, kind in sorted(memory.CELL_PARAMETERS.get(name, {}).items()):
        if kind != "colours":
            continue
        plan = caller_plan(writer)
        uses = draw_calls.uses_of(writer)
        todo, seen = [("entry", register)], set()
        while todo:
            key = todo.pop()
            if key in seen or key is None:
                continue
            seen.add(key)
            for reader, _node in uses.get(key, ()):
                if isinstance(reader, (ir.SetReg, ir.SetTemp)):
                    todo.append(draw_calls.key_of(writer, reader))
                elif id(reader) not in stores:
                    refuse(writer, f"a colours parameter (R{register}) read by a {type(reader).__name__} that is no "
                                   "cell's store the rule takes")
            for place, definitions in writer.vars.implicit.items():
                if key in definitions and place not in plan["handed"]:
                    refuse(writer, f"a colours parameter (R{register}) handed to a call or the end otherwise than as a "
                                   "colour parameter's byte")
        if stores:
            taken.add((name, register))


# ---- the callers ----

def callee_name(writer, statement):
    target, entry = writer.emitter.resolve(statement.target & 0xFFFFFF, getattr(statement, "entry", None))
    return writer.emitter.names.get(target)


def halve(writer, value, kind, callee):
    """The colour(s) of a constant attribute byte (or two) a caller hands: each byte halved, its ninth bit 0."""
    if kind == "cell":
        from . import cell_bytes
        return cell_bytes.halve_cell(writer, value, callee)    # (step 9 t9f)
    width = 8 if kind == "colour" else 16
    if value >> width:
        refuse(writer, f"a constant 0x{value:X} handed to {callee}'s {kind} wider than its byte(s)")
    if value & 0x0101 & ((1 << width) - 1):
        refuse(writer, f"a constant 0x{value:X} handed to {callee}'s {kind} with the character's ninth bit set")
    return ((value >> 1) & 0x7F) | (((value >> 9) & 0x7F) << 8 if kind == "colours" else 0)


def caller_plan(writer):
    """{"halved": id(an assignment of a constant) -> (it, the halved constant), "handed": the (id(call), register) the
    rule checked} of the writer's function's calls of functions of the option (worked out once)."""
    from . import draw_calls
    done = getattr(writer.function, "cell_parameters_plan", None)
    if done is not None:
        return done
    own = writer.function.name
    halved, handed, copies = {}, set(), set()
    for block in writer.function.blocks.values():
        for statement in block.statements + ([block.end] if block.end is not None else []):
            if not isinstance(statement, (ir.Call, ir.TailCall)) or getattr(statement, "target", None) is None:
                continue
            callee = callee_name(writer, statement)
            for register, kind in sorted(memory.CELL_PARAMETERS.get(callee, {}).items()):
                if kind == "attribute":
                    continue    # (a register the function makes its attribute bytes in, no parameter)
                called.add(callee)
                definitions = writer.vars.implicit.get((id(statement), register))
                if not definitions:
                    refuse(writer, f"a call of {callee} that hands it no R{register}")
                todo, seen = list(definitions), set()
                while todo:
                    definition = todo.pop()
                    if definition in seen:
                        continue
                    seen.add(definition)
                    if definition == ("entry", register) and kind_of(own, register) == kind:
                        continue    # (its own parameter of the kind, handed on)
                    assignment = draw_calls.defining(writer, definition)
                    copied = unwrap(assignment.value) if assignment is not None else None
                    setting = slot_setting(writer, assignment, copied) if isinstance(copied, ir.Stack) else None
                    if setting is not None:
                        copies.update((id(assignment), id(setting)))    # (a colour kept in a stack slot: its value)
                        todo.extend(draw_calls.definitions(writer, setting.value))
                        continue
                    if isinstance(copied, ir.Reg) and copied.bits >= 8:
                        copies.add(id(assignment))    # (a copy of a colour: the values it copies)
                        todo.extend(draw_calls.definitions(writer, copied))
                        continue
                    value = unwrap(assignment.value) if assignment is not None else None
                    if isinstance(value, ir.Const):
                        colour = halve(writer, value.value, kind, callee)
                        if id(assignment) in halved and halved[id(assignment)][1] != colour:
                            refuse(writer, f"a constant handed to {callee} and to a parameter of another kind")
                        halved[id(assignment)] = (assignment, colour)
                        continue
                    vector = byte_vector(writer, assignment.value) if assignment is not None else [None]
                    if kind == "colour" and vector[0] is not None and vector[0][0] == "p":
                        continue    # (a byte of its own "colours" parameter: a colour already)
                    refuse(writer, f"a call of {callee} whose R{register} is no constant attribute byte, no parameter "
                                   f"of its own of the kind, nor a byte of its colours parameter")
                handed.add((id(statement), register))
    uses = draw_calls.uses_of(writer)
    chain = [statement for statement, _colour in halved.values()] + [
        statement for block in writer.function.blocks.values() for statement in block.statements
        if id(statement) in copies]
    for assignment in chain:
        if isinstance(assignment, ir.SetStack):
            continue    # (a slot slot_setting found read once, by a copy)
        key = draw_calls.key_of(writer, assignment)
        if any(id(reader) not in copies for reader, _node in uses.get(key, ())) \
                or any(key in definitions and place not in handed
                       for place, definitions in writer.vars.implicit.items()):
            refuse(writer, "a constant attribute byte handed to a function of CELL_PARAMETERS read otherwise too")
    done = writer.function.cell_parameters_plan = {"halved": halved, "handed": handed}
    return done


def slot_setting(writer, reader, slot):
    """The one SetStack of a stack slot of 32 bits whose value is a register, the slot read once in the function, by
    'reader' (network_assignments_toggle_communication keeps the colour there across its first call); else None."""
    def overlaps(node):
        return node.offset < slot.offset + 4 and slot.offset < node.offset + node.bits // 8

    settings, reads = [], 0
    for block in writer.function.blocks.values():
        for statement in block.statements + ([block.end] if block.end is not None else []):
            if isinstance(statement, ir.SetStack) and overlaps(statement):
                settings.append(statement)
            reads += sum(1 for expression in ir.statement_expressions(statement) for node in ir.walk(expression)
                         if isinstance(node, ir.Stack) and overlaps(node))
    if slot.bits != 32 or reads != 1 or len(settings) != 1 or settings[0].offset != slot.offset \
            or settings[0].bits != 32 \
            or not isinstance(settings[0].value, ir.Reg) or unwrap(reader.value) is not slot:
        return None
    return settings[0]


def assignment(writer, statement):
    """The lines of a constant a caller hands as an attribute byte, the colour (halved); of a colour parameter's shift
    into its own variable, none; of a mask's assignment, the layer's call; else None."""
    from . import text_cells
    if getattr(writer, "cell_parameters_inside", False):
        return None
    cells = text_cells.plan(writer)
    if cells and not cells.inside and id(statement) in quiet:
        return []    # (the variable keeps the colour the parameter holds)
    if cells and not cells.inside and id(statement) in getattr(cells, "masks", {}):
        return mask_lines(writer, cells, statement)
    plan = caller_plan(writer)
    found = plan["halved"].get(id(statement))
    if found is None:
        return None
    value = statement.value
    statement.value = ir.Const(found[1], unwrap(value).bits)
    writer.cell_parameters_inside = True
    try:
        return writer.statement(statement)
    finally:
        statement.value = value
        writer.cell_parameters_inside = False


# ---- the checks ----

def cell_bytes_uncalled():
    from . import cell_bytes
    return cell_bytes.UNCALLED    # (functions only handing a "cell" on that the program calls nowhere, step 9 t9f)


def check_options():
    """Stops where memory.CELL_PARAMETERS is not of its shape (decompile.py, before the C)."""
    functions = set()
    for entry in memory.TEXT_CELL_CALLS.values():
        functions |= set(entry["functions"])
    for function, registers in sorted(memory.CELL_PARAMETERS.items()):
        if function not in functions and set(registers.values()) != {"cell"}:    # (a "cell" one may only hand it on)
            raise SystemExit(f"CELL_PARAMETERS: {function} is no function of TEXT_CELL_CALLS'")
        if not isinstance(registers, dict) or not registers or not all(
                isinstance(register, int) and 0 <= register < 32 and kind in KINDS
                for register, kind in registers.items()):
            raise SystemExit(f"CELL_PARAMETERS: {function}: registers (numbers) and their kinds ({', '.join(KINDS)})")


def check_used():
    """Stops where a function of memory.CELL_PARAMETERS had no parameter the rule took, or no call (decompile.py, after
    the C)."""
    for function, registers in sorted(memory.CELL_PARAMETERS.items()):
        for register in sorted(registers):
            if (function, register) not in taken:
                raise SystemExit(f"CELL_PARAMETERS: {function}: its R{register} is in no cell the rule takes")
        if function not in called and set(registers.values()) != {"attribute"} and function not in cell_bytes_uncalled():
            raise SystemExit(f"CELL_PARAMETERS: {function}: no call of it hands it a colour")
