"""
Name:        state_tables.py
Description: a record of an array of the game's state reached by its number where the code reaches it by an address:
             through a table of the program ROM's that holds each record's byte offset from a base
             (memory.STATE_OFFSET_TABLES), or as the array's address plus the number shifted by the record's size and
             cut to 16 bits (memory.STATE_SHIFTED_NUMBERS): &game->race_copies[player], not
             pointer_to(race_copy_offsets[player] + GAME_VARIABLES) or pointer_to(RACE_COPY_1 + (uint16_t)(player << 7))
Version:     0.1.0
Created:     03-12-2026
Modified:    03-12-2026
Author:      Sebastian Toyos

OutRunners keeps a race record for each player in the work RAM, game->race_copies[8], and reaches player p's through
a table of the program's data: GAME_VARIABLES + race_copy_offsets[p] (1C00, 1C80 ... 1F80), or RACE_COPY_1 +
race_copy_player_offsets[p] (0, 80 ... 380). symbols.txt says what the values are: "u32 race@20E000", byte offsets
from 20E000 to a struct race. Where the table is one of memory.STATE_OFFSET_TABLES, and its entry i is, for every
record of the array of the state's the base and the offsets lead into, the offset of record i, the sum is that record
by its number. The entries are checked against the program ROM's bytes (the first as many as the array has records,
all of them inside the table: up to its count, or to the next table); one that is not stops the decompile. The same
sum read as a number, with a constant that leads to a place inside the record, is that place's address
(address_of(&game->race_copies[player].racer_count)).

What the table says nothing of is the number: for one past the array's records the original reads past them in the
table (another table's values, a text) and reaches no record of the array. So the option says for each table how the
number stays below the array's count: "proved", the decompiler shows it from what the number is worked out of (its
widths, masks and the values its registers are set to), or stops; "data", the profile's word, for numbers the state
holds (the players of a race's order, which the link brings in).

Elsewhere the code shifts the number by the record's size with a 16-bit shift (shl.h #7) and adds the address of the
array's first record: the cut changes nothing while the number shifted fits 16 bits, and the address is then the
number's record, the same bytes as the C's &game->race_copies[number] for any such number. memory.STATE_SHIFTED_NUMBERS
says, for each function and array, how the number fits: "proved", from its widths (a byte), or stops; "data", the
profile's word.
"""
import re

from v60 import ir

from . import memory
from . import pointers


def table_read(node):
    """(the table's address, the element number) of a 32-bit read of a table of the program ROM's by a number, or
    None."""
    if not isinstance(node, ir.Load) or node.bits != 32:
        return None
    parts = memory.based(node.address)
    if parts is None or not memory.program_rom(parts[0]):
        return None
    index = memory.element_index(parts[1], 32)
    return (memory.own_copy(parts[0]), index) if index is not None else None


def sum_parts(node):
    """(constant, the other term) of a 32-bit value that is a constant plus something else, or None."""
    while isinstance(node, ir.Op) and node.name in ("trunc", "fits", "zext") and node.bits >= 32:
        node = node.args[0]
    if not (isinstance(node, ir.Op) and node.name == "add" and node.bits >= 32 and len(node.args) == 2):
        return None
    for constant, other in (node.args, tuple(reversed(node.args))):
        if isinstance(constant, ir.Const) and not isinstance(other, ir.Const):
            return constant.value & 0xFFFFFFFF, other
    return None


def checked(writer, address):
    """(member, count, base, name, struct) of the array of the state's the table at 'address' leads into, its entries
    checked against the program ROM (once a table), or None for a table memory.STATE_OFFSET_TABLES does not name."""
    emitter = writer.emitter
    known = getattr(emitter, "state_offset_tables", None)
    if known is None:
        known = emitter.state_offset_tables = {}
    if address in known:
        return known[address]
    item = emitter.memory.tables.get(address)
    if item is None or item.name not in memory.STATE_OFFSET_TABLES:
        known[address] = None
        return None
    name = item.name
    found = pointers.TARGETS.get(("global", address))
    kind = pointers.link_kind(found[0]) if found is not None and found[1] == 32 else None
    if kind is None or kind[0] != "to":
        raise SystemExit(f"STATE_OFFSET_TABLES: {name}: symbols.txt says no STRUCT@BASE of its 32-bit values")
    _to, _target, struct, base, extra = kind
    if extra:
        raise SystemExit(f"STATE_OFFSET_TABLES: {name}: its values are offsets from {base:06X} + {extra:X}, no base")
    if memory.STATE_OFFSET_TABLES[name] not in ("proved", "data"):
        raise SystemExit(f"STATE_OFFSET_TABLES: {name}: {memory.STATE_OFFSET_TABLES[name]!r}, neither \"proved\" "
                         "nor \"data\"")
    size = pointers.STRUCTS.get(struct, 0)
    first = emitter.read32(address)
    block = next(((start, member, count) for start, member, block_struct, count in memory.STATE_BLOCKS
                  if block_struct == struct and count > 1 and (base + first) & memory.ADDRESS_MASK == start), None)
    if block is None:
        raise SystemExit(f"STATE_OFFSET_TABLES: {name}: its first value, {base:06X} + {first:X}, is the start of no "
                         f"array of struct {struct} of the state's")
    start, member, count = block
    following = [other for other in emitter.memory.tables if other > address]
    room = item.count if item.count is not None else (min(following) - address) // 4 if following else None
    if room is None or room < count:
        raise SystemExit(f"STATE_OFFSET_TABLES: {name}: {room if room is not None else 'no known number of'} "
                         f"entries, fewer than {member}'s {count} records")
    for number in range(count):
        value = emitter.read32(address + 4 * number)
        if (base + value) & memory.ADDRESS_MASK != start + number * size:
            raise SystemExit(f"STATE_OFFSET_TABLES: {name}[{number}] is {value:X}: {base:06X} + it is not the start of "
                             f"{memory.STATE}->{member}[{number}] ({start + number * size:06X})")
    known[address] = (member, count, base, name, struct)
    return known[address]


def numbered(writer, constant, term):
    """(member, the number's C, struct, the distance into the record) for 'constant' + 'term', a table's value
    (memory.STATE_OFFSET_TABLES) and its base and a constant less than a record on, or None."""
    read = table_read(term)
    found = checked(writer, read[0]) if read is not None else None
    if found is None:
        return None
    member, count, base, name, struct = found
    distance = (constant - base) & 0xFFFFFFFF
    if distance >= pointers.STRUCTS[struct]:
        return None    # (a place that is no record of the array's: as the original has it)
    index = read[1]
    if memory.STATE_OFFSET_TABLES[name] == "proved":
        largest = writer.largest(index)
        if largest is None or largest >= count:
            raise SystemExit(f"STATE_OFFSET_TABLES: {writer.function.name}: {name}[{writer.printer.any(index).text}], "
                             f"no number shown to be below {count}")
    used(writer.emitter).add(name)
    return member, writer.record_number(index), struct, distance


def shifted(writer, constant, term):
    """(member, the number's C, struct, 0) for 'constant' + 'term', the address of a record of an array of the state's
    plus a number shifted by the record's size and cut to 16 bits, where memory.STATE_SHIFTED_NUMBERS names the
    function and the array; None for any other value."""
    if not (isinstance(term, ir.Op) and term.name == "zext" and term.bits == 32):
        return None
    shift = term.args[0]
    if not (isinstance(shift, ir.Op) and shift.name == "shl" and shift.bits == 16 and isinstance(shift.args[1], ir.Const)):
        return None
    amount = shift.args[1].value
    for start, member, struct, count in memory.STATE_BLOCKS:
        size = pointers.STRUCTS.get(struct, 0) if struct is not None else 0
        how = memory.STATE_SHIFTED_NUMBERS.get((writer.function.name, member))
        if how is None or count < 2 or size != 1 << amount or not start <= constant < start + size * count \
                or (constant - start) % size:
            continue
        number = shift.args[0]
        while isinstance(number, ir.Op) and number.name in ("fits", "zext") and number.args[0].bits <= number.bits:
            number = number.args[0]
        if how == "proved":
            largest = writer.largest(number)
            if largest is None or largest << amount > 0xFFFF:
                raise SystemExit(f"STATE_SHIFTED_NUMBERS: {writer.function.name}: {writer.printer.any(number).text} << "
                                 f"{amount}, not shown to fit 16 bits")
        elif how != "data":
            raise SystemExit(f"STATE_SHIFTED_NUMBERS: ({writer.function.name}, {member}): {how!r}, neither \"proved\" "
                             "nor \"data\"")
        first = (constant - start) // size
        index = number if not first else ir.op("add", (number, ir.Const(first, number.bits)), number.bits)
        used(writer.emitter).add((writer.function.name, member))
        return member, writer.record_number(index), struct, 0
    return None


def new_record(writer, statement):
    """True where 'statement' sets a register to the record of a state's array that the number the register held
    picks, shifted (memory.STATE_SHIFTED_NUMBERS: R10 = 20FC00 + (uint16_t)(R10 << 7)): a variable of its own, the
    record's pointer, not the number changed (variables.Variables, through emit.FunctionWriter.new_kind)."""
    if not memory.STATE_SHIFTED_NUMBERS or not isinstance(statement, ir.SetReg) \
            or not any(function == writer.function.name for function, _member in memory.STATE_SHIFTED_NUMBERS):
        return False
    parts = sum_parts(statement.value)
    term = parts[1] if parts is not None else None
    if not (isinstance(term, ir.Op) and term.name == "zext" and isinstance(term.args[0], ir.Op)
            and term.args[0].name == "shl" and term.args[0].bits == 16):
        return False
    number = term.args[0].args[0]
    while isinstance(number, ir.Op) and number.name in ("fits", "zext"):
        number = number.args[0]
    return number == ir.Reg(statement.index) and any(
        start <= parts[0] < start + pointers.STRUCTS.get(struct, 0) * count
        for start, member, struct, count in memory.STATE_BLOCKS
        if struct is not None and (writer.function.name, member) in memory.STATE_SHIFTED_NUMBERS)


def record(writer, node, struct):
    """C for a pointer to a 'struct' where 'node' is a table's value plus its base and the table is one of
    memory.STATE_OFFSET_TABLES, or a shifted number of memory.STATE_SHIFTED_NUMBERS: &game->member[number]; None for
    any other value."""
    if not (memory.STATE_OFFSET_TABLES or memory.STATE_SHIFTED_NUMBERS) or memory.STATE is None:
        return None
    parts = sum_parts(node)
    if parts is None:
        return None
    found = numbered(writer, *parts) or shifted(writer, *parts)
    if found is None or found[2] != struct or found[3]:
        return None
    return f"&{memory.STATE}->{found[0]}[{found[1]}]"


def place(writer, node, distance):
    """C for the address 'distance' bytes on from 'node', a table's value whose base and records
    memory.STATE_OFFSET_TABLES gives, where a place of the record starts there: address_of(&game->member[number]),
    address_of(&game->member[number].field); None for any other."""
    if not memory.STATE_OFFSET_TABLES or memory.STATE is None or not isinstance(node, ir.Load) or node.bits != 32:
        return None
    found = numbered(writer, distance & 0xFFFFFFFF, node)
    if found is None:
        return None
    member, number, struct, inside = found
    if not inside:
        return f"address_of(&{memory.STATE}->{member}[{number}])"
    path = writer.member_path(struct, inside)
    return f"address_of(&{memory.STATE}->{member}[{number}].{path})" if path is not None else None


def used(emitter):
    """The tables of memory.STATE_OFFSET_TABLES and the pairs of memory.STATE_SHIFTED_NUMBERS the C has reached a
    record through so far."""
    if not hasattr(emitter, "state_offset_used"):
        emitter.state_offset_used = set()
    return emitter.state_offset_used


def check_used(emitter):
    """Stops where a table of memory.STATE_OFFSET_TABLES, or a pair of memory.STATE_SHIFTED_NUMBERS, leads the C to no
    record (a name misspelt, or reads the C writes another way)."""
    for name in sorted(set(memory.STATE_OFFSET_TABLES) - used(emitter)):
        raise SystemExit(f"STATE_OFFSET_TABLES: {name}: no record of the state's is reached through it")
    for function, member in sorted(set(memory.STATE_SHIFTED_NUMBERS) - used(emitter)):
        raise SystemExit(f"STATE_SHIFTED_NUMBERS: {function} reaches no record of {member} by a shifted number")


def drop_unread(named, texts):
    """Forgets the tables of memory.STATE_OFFSET_TABLES that no line of the C 'texts' reads (their comments aside):
    the C reaches every record by its number, and nothing is left for the name to declare, nor for the runtime to
    load."""
    words = set()
    for text in texts:
        words.update(re.findall(r"\w+", re.sub(r"/\*.*?\*/", "", text, flags=re.S)))
    for address in [address for address, item in named.tables.items()
                    if item.name in memory.STATE_OFFSET_TABLES and item.name not in words]:
        del named.tables[address]
