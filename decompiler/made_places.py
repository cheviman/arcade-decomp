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
from . import state_tables

USED = set()    # (the functions with a field written through the pointer its number was made from)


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
