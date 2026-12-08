"""
Name:        made_places.py
Description: a field of a structure of the state's that the code reaches through a number it made from a pointer the
             C keeps (memory.STATE_MADE_PLACES): the field through that pointer, screen->accepted_players[player], not
             SCREEN(entry_place - 0x300u)->accepted_players[player]
Version:     0.1.0
Created:     07-12-2026
Modified:    07-12-2026
Author:      Sebastian Toyos

The original keeps the address of a place inside a record in a register and reaches the record's fields through it
("movea.w 300[R25], R14", then "test.b [R14](R3)"). Where the C has to keep that register a number (it hands the
address on: a result, a call that takes an address, the context register the next handler reads), the fields
through it were a view of the record over the number less the place's offset. Here every definition that reaches
the read is the pointer the C keeps to the record (screen, a local race) plus a constant, or the variable itself
moved by constants from such a definition, all of them leaving it as far into the record as pointers.py's note of
the access says; and no path from that definition to the read assigns the pointer: the read is the record's field
through that pointer.
"""
from v60 import ir

from . import block_numbers
from . import memory
from . import pointers
from . import state_tables

USED = set()    # (the functions with a field written through the pointer its number was made from)
NUMBER_PLACES = set()    # (the functions with a number that then is a place of the state's: STATE_NUMBER_PLACES)
LINKED_COPIES = set()    # (the functions with a copy or fill through a link field's pointer: STATE_LINKED_COPIES)


def _statements(block):
    return block.statements + ([block.end] if block.end is not None else [])


def _positions(writer):
    """{id(statement): (label, position)} of the function's statements and block ends as they are now."""
    found = {}
    for label, block in writer.function.blocks.items():
        for position, statement in enumerate(_statements(block)):
            found[id(statement)] = (label, position)
    return found


def _defines(writer, statement, name):
    """True where 'statement' assigns the function's own variable 'name'."""
    return any(writer.vars.def_name(statement, index) == name for index in writer.vars.statement_defs(statement))


def _rom_read(node):
    """True where the load 'node' reads the program ROM (a table of it by a number), which no write changes."""
    parts = memory.based(node.address)
    if parts is None:
        parts = (node.address.value & 0xFFFFFFFF, None) if isinstance(node.address, ir.Const) else None
    return parts is not None and memory.program_rom(parts[0])


def _changes(writer, statement, pointer):
    """True where 'statement' may change 'pointer': ("global", index) the global a context register is (assigned, or
    written by a call), ("local", name) one of the function's own variables, ("expression", node) a pointer the C
    reads from memory or works out from registers (any store or call, an assignment of a register it reads)."""
    if pointer[0] == "local":
        return _defines(writer, statement, pointer[1])
    if pointer[0] == "expression":
        nodes = list(ir.walk(pointer[1]))
        if isinstance(statement, (ir.Store, ir.Call, ir.TailCall, ir.Effect)) \
                and any(isinstance(node, ir.Load) and not _rom_read(node) for node in nodes):
            return True    # (a link field read from work RAM: any write may change it)
        read = {node.index for node in nodes if isinstance(node, ir.Reg)}
        if isinstance(statement, ir.SetReg):
            return statement.index in read
        if isinstance(statement, (ir.Call, ir.TailCall, ir.Effect)):
            return any(variable[0] == "r" and variable[1] in read
                       for variable in writer.emitter.flow.statement_writes(statement))
        return False
    if isinstance(statement, ir.SetReg):
        return statement.index == pointer[1]
    if isinstance(statement, (ir.Call, ir.TailCall, ir.Effect)):
        return any(variable[0] == "r" and variable[1] == pointer[1]
                   for variable in writer.emitter.flow.statement_writes(statement))
    return False


def _changed_between(writer, start, end, pointer, variable):
    """True where some path from statement 'start' to statement 'end' that does not assign the variable 'variable'
    again passes a statement that changes 'pointer' (or where 'start' is not found)."""
    positions = _positions(writer)
    if id(start) not in positions:
        return True
    blocks = writer.function.blocks
    label, position = positions[id(start)]
    pending, seen = [(label, position + 1, False)], set()
    while pending:
        label, position, changed = pending.pop()
        statements = _statements(blocks[label])
        stopped = False
        for at in range(position, len(statements)):
            statement = statements[at]
            if (label, at, changed) in seen:
                stopped = True
                break
            seen.add((label, at, changed))
            if statement is end:
                if changed:
                    return True
                stopped = True
                break
            if variable is not None and _defines(writer, statement, variable):
                stopped = True
                break
            changed = changed or _changes(writer, statement, pointer)
        if not stopped:
            pending.extend((successor, 0, changed) for successor in blocks[label].successors())
    return False


def _loaded(writer, node, struct):
    """The C of the pointer to a 'struct' that the load 'node' reads, a link field of a record's
    (host_of(screen)->race); None for any other."""
    if not isinstance(node, ir.Load)             or not (writer.emitter.rom_fields or writer.emitter.record_fields or writer.emitter.global_fields):
        return None
    place = writer.memory(node.address, node.bits, id(node))
    rom = writer.rom_field(place[0]) if place is not None else None
    if rom is None:
        return None
    base_text, family, member, kind, _bias = rom
    if kind != struct:
        member = writer.emitter.rom_aliases.get((family, member), (None, None))
        if member[1] != struct:
            return None
        member = member[0]
    return writer.rom_host(base_text, family, member)


def _maker(writer, value, struct):
    """(pointer, its C, the constant, True where the C is a record rather than a pointer to it) where 'value' is a
    pointer the C keeps to a 'struct' plus a constant, or the pointer alone, or a link field that holds one
    (host_of(screen)->race), or the address of a record of an array of the state's by its number
    (game->race_copies[racer]); None for any other value."""
    numbered = state_tables.record(writer, value, struct) or block_numbers.record(writer, value, struct)
    if numbered is not None and numbered.startswith("&"):
        return ("expression", value), numbered[1:], 0, True
    constant = 0
    if isinstance(value, ir.Op) and value.name == "add" and len(value.args) == 2:
        for kept, number in (value.args, tuple(reversed(value.args))):
            if isinstance(number, ir.Const) and not isinstance(kept, ir.Const):
                value, constant = kept, number.value & 0xFFFFFFFF
                break
        else:
            return None
    if isinstance(value, ir.Load):
        loaded = _loaded(writer, value, struct)
        return (("expression", value), loaded, constant, False) if loaded is not None else None
    if not isinstance(value, ir.Reg):
        return None
    held = writer.kept_node(value)
    if held is None or held[1] != struct:
        return None
    own = ("global", value.index) if writer.kept_pointer(value.index) is not None else ("local", held[0])
    return own, held[0], constant, False


def pointer(writer, base, struct, offset):
    """(C, True where it is the record rather than a pointer to it) of the 'struct' whose field the register read
    'base' (one of the function's own variables, a number) reaches 'offset' bytes into it, as pointers.py notes: the
    pointer the number was made from (screen), the record it was the address of (game->race_copies[racer]); None
    where that is not so on every path."""
    if not memory.STATE_MADE_PLACES or not hasattr(writer, "vars"):
        return None
    if isinstance(base, ir.Temp):
        # (a read-modify-write's address the instruction binds once: a pointer the C has plus a constant, or a
        # register plus a constant)
        bound = [statement for block in writer.function.blocks.values() for statement in block.statements
                 if isinstance(statement, ir.SetTemp) and statement.temp.name == base.name]
        if len(bound) != 1:
            return None
        value = bound[0].value
        made = _maker(writer, value, struct)
        read = writer.vars.statement_of(writer.statement_reading(base))
        if made is not None and made[2] == offset & 0xFFFFFFFF and read is not None \
                and not _changed_between(writer, bound[0], read, made[0], None):
            USED.add(writer.function.name)
            return made[1], made[3]
        if isinstance(value, ir.Op) and value.name == "add" and len(value.args) == 2 \
                and isinstance(value.args[0], ir.Reg) and isinstance(value.args[1], ir.Const):
            offset, value = (offset - value.args[1].value) & 0xFFFFFFFF, value.args[0]
        base = value
    if not isinstance(base, ir.Reg) or not writer.own_web(base):
        return None
    variable = writer.vars.use_name(base)
    read = writer.vars.statement_of(writer.statement_reading(base))
    if variable is None or read is None:
        return None
    found = set()

    def follow(node, wanted, seen):
        """True where every definition reaching 'node' is made from a kept pointer 'wanted' bytes before the
        place, or moves the variable by a constant from one."""
        definitions = writer.reaching(node)
        if not definitions:
            return False
        for definition in definitions:
            if definition[0] != "def" or definition in seen:    # (a variable a loop moves: no one place)
                return False
            statement = writer.vars.statement_of(definition[1])
            if not isinstance(statement, ir.SetReg):
                return False
            value = statement.value
            if isinstance(value, ir.Op) and value.name in ("add", "sub") and len(value.args) == 2 \
                    and isinstance(value.args[0], ir.Reg) and isinstance(value.args[1], ir.Const) \
                    and writer.own_web(value.args[0]) and writer.vars.use_name(value.args[0]) == variable:
                step = value.args[1].value & 0xFFFFFFFF
                step -= (1 << 32) if step & 0x80000000 else 0
                step = -step if value.name == "sub" else step
                if not follow(value.args[0], (wanted - step) & 0xFFFFFFFF, seen | {definition}):
                    return False
                continue
            made = _maker(writer, value, struct)
            if made is None or made[2] != wanted:
                return False
            if _changed_between(writer, statement, read, made[0], variable):
                return False
            found.add((made[1], made[3]))
        return True

    if getattr(writer, "_made_following", False):
        return None    # (a field the address of a link field's load reaches, which may be this variable's own)
    writer._made_following = True
    try:
        whole = follow(base, offset & 0xFFFFFFFF, frozenset())
    finally:
        writer._made_following = False
    if not whole or len(found) != 1:
        return None
    USED.add(writer.function.name)
    return next(iter(found))


def check_used():
    """Stops the decompile where memory.STATE_MADE_PLACES is set and no field is written through the pointer its
    number was made from."""
    if memory.STATE_MADE_PLACES and not USED:
        raise SystemExit("STATE_MADE_PLACES: no field of the state's is reached through a number made from a pointer "
                         "the C keeps")


def number_place(writer, statement):
    """True where 'statement' sets a register of the function's own that holds a number (pointers.py notes no place
    it points at) to a place of the state's worked out from that number and a pointer the program keeps in a
    register (kept_pointer: screen + 3800 + 8 * half; one pointers.py notes after it: a structure or an array of
    values of the work RAM's, not the program ROM's, not the board's): with memory.STATE_NUMBER_PLACES, a variable
    of its own (FunctionWriter.new_kind), the place, not the number changed; and where it moves a register at a field
    of a structure of the state's on to the values of an array of the state's after it, another kind (screen + F84,
    the stretches' count, then stretch_ends): the values a variable of their own."""
    if not memory.STATE_NUMBER_PLACES or not isinstance(statement, ir.SetReg) or statement.index in writer.context:
        return False
    moves = getattr(writer.fields, "moves", None)
    found = moves.get(id(statement)) if moves else None
    if found is None or found[1] is None:
        return False
    kind, held = found[1][0], found[0].get(statement.index)
    if kind not in pointers.STRUCTS or kind in pointers.ROM_STRUCTS or kind in pointers.BOARD_STRUCTS:
        return False
    nodes = list(ir.walk(statement.value))
    if not any(isinstance(node, ir.Reg) and node.index == statement.index for node in nodes):
        return False    # (a value of its own anyway)
    if held is not None:
        # (a field of a structure of the state's, then the values of an array of the state's after it: screen + F84,
        # the stretches' count, then their ends)
        if held[0] == kind or kind not in pointers.ELEMENTS or held[0] in pointers.ELEMENTS \
                or held[0] not in pointers.STRUCTS or held[0] in pointers.ROM_STRUCTS \
                or held[0] in pointers.BOARD_STRUCTS:
            return False
        NUMBER_PLACES.add(writer.function.name)
        return True
    if not any(isinstance(node, ir.Reg) and node.index != statement.index and writer.kept_pointer(node.index) is not None
               for node in nodes):
        return False    # (an address made of the number alone, a constant base: the number it is)
    NUMBER_PLACES.add(writer.function.name)
    return True


def check_number_places():
    """Stops the decompile where memory.STATE_NUMBER_PLACES is set and no number is then a place of the state's."""
    if memory.STATE_NUMBER_PLACES and not NUMBER_PLACES:
        raise SystemExit("STATE_NUMBER_PLACES: no register holds a number and then the place of the state's it picks")


def loaded_pointer(writer, node, struct):
    """With memory.STATE_LINKED_COPIES, the C of the pointer to a 'struct' that the load 'node' reads, where it reads a
    link field the C keeps as a pointer (host_of(screen)->race), for a copy or fill of a part of its record; None
    for any other."""
    if not memory.STATE_LINKED_COPIES:
        return None
    found = _loaded(writer, node, struct)
    if found is not None:
        LINKED_COPIES.add(writer.function.name)
    return found


def check_linked_copies():
    """Stops the decompile where memory.STATE_LINKED_COPIES is set and no copy or fill goes through a link field's
    pointer."""
    if memory.STATE_LINKED_COPIES and not LINKED_COPIES:
        raise SystemExit("STATE_LINKED_COPIES: no copy or fill of a record's part goes through a link field the C "
                         "keeps as a pointer")


LINKED_FAMILIES = set()    # (the functions with a place in a linked object's family view: LINKED_FAMILY_PLACES)
SLICE_MOVES = set()    # (the functions with a copy between slices of two structures' arrays: TYPED_SLICE_MOVES)
MEMBER_COPIES = set()    # (the functions with a copy of members into a device's places: MEMBER_DEVICE_COPIES)


def check_linked_families():
    """Stops the decompile where memory.LINKED_FAMILY_PLACES, TYPED_SLICE_MOVES or MEMBER_DEVICE_COPIES is set and
    none of its C is written."""
    if memory.LINKED_FAMILY_PLACES and not LINKED_FAMILIES:
        raise SystemExit("LINKED_FAMILY_PLACES: no place inside an object a link of a family leads to is in that "
                         "family's view")
    if memory.TYPED_SLICE_MOVES and not SLICE_MOVES:
        raise SystemExit("TYPED_SLICE_MOVES: no copy between values of arrays of two different structures is a memcpy "
                         "of the slices")
    if memory.MEMBER_DEVICE_COPIES and not MEMBER_COPIES:
        raise SystemExit("MEMBER_DEVICE_COPIES: no copy into a device's places is one of members of a structure one "
                         "after the other")
