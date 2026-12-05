"""The state's arrays of values the C keeps typed pointers into (memory.STATE_VALUE_ARRAYS).

A variable of symbols.txt with a count (var NAME[COUNT] TYPE) is an array of plain values in the state's structure
(sound->screen_1_pitch_bends[16]). Where the code keeps a pointer into one (the original's address of a value, a
base plus a channel's offset), STATE_VALUE_ARRAYS names the array's "elements" kind, and the array is one of the
arrays of values the C keeps pointers of the host's into (memory.board_arrays(), with memory.BOARD_POINTERS: those of
the board's memories, whose owner, memory.block_owner, is the state's pointer where the array is in no area of the
board's): the pointer is uint16_t *bend_entry = &sound->screen_1_pitch_bends[channel], read and written as
bend_entry[0], with no address in between.
"""
from v60 import ir

from decompiler import memory
from decompiler import pointers

USED = set()      # the functions whose C keeps a pointer into one of the arrays (state_arrays.indexed_place)
PAIRED = set()    # the functions whose C stores a value of one at once where the Z80 stores its bytes (pair_stores)
KEPT = []         # the stores pair_stores makes


def use(names):
    """Makes the arrays of memory.STATE_VALUE_ARRAYS the arrays of values the C keeps typed pointers into: their
    blocks (memory.BOARD_BLOCKS) and their places (pointers.BOARD_ARRAY_PLACES), from the variables 'names'
    (disassemble.Names) gives with a count; nothing when it is empty. Stops the decompile at an array it cannot take."""
    if not memory.STATE_VALUE_ARRAYS:
        return
    by_name = {name: (address, kind) for address, (name, kind) in names.variables.items()}
    blocks = []
    for member, kind in sorted(memory.STATE_VALUE_ARRAYS.items()):
        if member not in by_name:
            raise SystemExit(f"STATE_VALUE_ARRAYS: {member} is no variable of the symbols")
        address, value_type = by_name[member]
        count = names.counts.get(address)
        if count is None:
            raise SystemExit(f"STATE_VALUE_ARRAYS: {member} has no count (var {member}[COUNT])")
        if kind not in pointers.ELEMENTS:
            raise SystemExit(f"STATE_VALUE_ARRAYS: {member}'s {kind} is no \"elements\" kind of the symbols")
        if pointers.ELEMENTS[kind] != value_type or kind in pointers.UNALIGNED:
            raise SystemExit(f"STATE_VALUE_ARRAYS: {member} is of {value_type}, its {kind} of "
                             f"{pointers.ELEMENTS[kind]}" + (" unaligned" if kind in pointers.UNALIGNED else ""))
        if not memory.work_ram(address) or memory.hardware_area(address) is not None:
            raise SystemExit(f"STATE_VALUE_ARRAYS: {member} is not in the state's memory")
        blocks.append((address, member, kind, count))
    memory.BOARD_BLOCKS = tuple(blocks)
    memory.BOARD_POINTERS = True
    memory.BOARD_ARRAY_HELPERS = False
    memory.ARRAY_INDEXES = {}
    pointers.BOARD_ARRAY_PLACES = tuple((start, start + memory.element_bytes(kind) * count, kind,
                                         memory.element_bytes(kind)) for start, _member, kind, count in blocks)
    pointers.HALF_KINDS = frozenset()
    pointers.VALUE_ARRAY_PLACES = pointers.BOARD_ARRAY_PLACES


def start_and_count(args):
    """(the constant, the other term) of a sum of two terms one of which is a constant, else None."""
    if len(args) != 2 or sum(isinstance(arg, ir.Const) for arg in args) != 1:
        return None
    return (args[0], args[1]) if isinstance(args[0], ir.Const) else (args[1], args[0])


def indexed_kind(args, zeros):
    """pointers.kind_of's, for the sum 'args' of the start of an array of pointers.VALUE_ARRAY_PLACES (or of one of its
    values) and a number of its values the code works out, a multiple of their bytes as far as 'zeros' shows: a
    pointer to one of them, (kind, 0). None for any other sum."""
    found = start_and_count(args)
    if found is None:
        return None
    constant, count = found
    value = constant.value & pointers.ADDRESS_MASK
    for start, end, kind, size in pointers.VALUE_ARRAY_PLACES:
        if start <= value < end and not (value - start) % size:
            whole = pointers.low_zeros(count, zeros) >= size.bit_length() - 1
            return (kind, 0) if whole else None
    return None


def indexed_place(writer, node, struct):
    """C for a pointer to a value of an array of memory.STATE_VALUE_ARRAYS (its kind 'struct') where the original adds
    a number of its values the code works out to the array's start, or to one of its values' places:
    &sound->screen_1_pitch_bends[sound->screen_1_midi_status & 0xFu]. None for any other value."""
    if not pointers.VALUE_ARRAY_PLACES or not isinstance(node, ir.Op) or node.name != "add" \
            or node.bits != pointers.POINTER_BITS:
        return None
    found = start_and_count(node.args)
    if found is None:
        return None
    constant, count = found
    count = INLINED.get(id(count), count)    # (a register inline_counts puts the number it holds in place of)
    value = memory.array_value(constant.value & pointers.ADDRESS_MASK)
    if value is None or value[2] != struct or not any(start == value[0] for start, *_ in pointers.VALUE_ARRAY_PLACES):
        return None
    start, member, kind, _count, number = value
    index = memory.element_index(count, memory.element_bytes(kind) * 8)
    if index is None:
        return None
    text = writer.expr(index if not number else ir.op("add", (index, ir.Const(number, index.bits)), index.bits))
    USED.add(writer.function.name)
    return f"&{memory.block_owner(start)}->{member}[{text}]"


def pair_stores(writer, statements):
    """The stores of a value of 16 bits of an array of memory.STATE_VALUE_ARRAYS a byte at a time, its low byte and
    then its high one through the same pointer (the Z80's ld (hl),c; inc hl; ld (hl),b), as one store of the value
    (bend_entry[0] = ...): the writer's fills (the store of the two that it is) and filled (the other). Nothing at a
    pair of any other kind. Their order is the Z80's, its low byte first: no other code runs between them."""
    for at in range(1, len(statements)):
        low, high = statements[at - 1], statements[at]
        if not (isinstance(low, ir.Store) and isinstance(high, ir.Store) and low.bits == high.bits == 8):
            continue
        low_hit, high_hit = writer.fields.get(id(low)), writer.fields.get(id(high))
        if low_hit is None or high_hit is None or low_hit[0] != high_hit[0] or low_hit[0] not in value_kinds(16) \
                or (low_hit[1], high_hit[1]) != (0, 1) or low_hit[2:] != high_hit[2:]:
            continue
        value = ir.op("or", (ir.op("zext", (low.value,), 16),
                             ir.op("shl", (ir.op("zext", (high.value,), 16), ir.Const(8, 16)), 16)), 16)
        whole = ir.Store(low.address, value, 16)
        writer.fields[id(whole)] = low_hit
        KEPT.append(whole)    # (kept: the fields are by the node's id)
        writer.fills[id(low)] = writer.statement(whole)[0]
        writer.filled.add(id(high))
        PAIRED.add(writer.function.name)


def value_kinds(bits):
    """The elements kinds of the arrays of memory.STATE_VALUE_ARRAYS whose values are of 'bits' bits."""
    return {kind for _start, _end, kind, size in pointers.VALUE_ARRAY_PLACES if size * 8 == bits}


def is_value_kind(struct):
    """True for the elements kind of an array of memory.STATE_VALUE_ARRAYS (a pointer into it is no paged record's:
    emit.walk_steps counts no paged walk of it, memory.STATE_PAGED_WALKS)."""
    return any(kind == struct for _start, _end, kind, _size in pointers.VALUE_ARRAY_PLACES)


def inline_counts(writer, statements):
    """A register set to a number of values of an array of memory.STATE_VALUE_ARRAYS that the code adds to the
    array's start further on in 'statements', where nothing else reads what it is set to and nothing but the Z80's time
    comes in between (the Z80's add a,a; ld e,a; ld d,0 kept in DE, whose D the code goes on with: take_voice's
    channel_offset): the number in the value's place (indexed_place, &sound->screen_1_pitch_bends[voice_channel]),
    and the register's assignment left out of the C (the writer's filled)."""
    for at, definition in enumerate(statements):
        if not isinstance(definition, ir.SetReg):
            continue
        mine = ("def", id(definition))
        found = None
        for use in range(at + 1, len(statements)):
            for expression in ir.statement_expressions(statements[use]):
                for node in ir.walk(expression):
                    parts = start_and_count(node.args) if isinstance(node, ir.Op) and node.name == "add" \
                        and node.bits == pointers.POINTER_BITS else None
                    if parts is not None and isinstance(parts[1], ir.Reg) and parts[1].index == definition.index \
                            and {each[:2] for each in writer.reaching(parts[1])} == {mine}:
                        found = found or (use, parts)
        if found is None:
            continue
        use, (constant, reader) = found
        place = next((size for start, end, _kind, size in pointers.VALUE_ARRAY_PLACES
                      if start <= constant.value & pointers.ADDRESS_MASK < end and not (constant.value - start) % size),
                     None)
        if place is None or place == 1 or memory.element_index(definition.value, place * 8) is None:
            continue    # (a value of a byte: the register holds its number already)
        readers = [node for statement in all_statements(writer) for expression in ir.statement_expressions(statement)
                   for node in ir.walk(expression)
                   if isinstance(node, ir.Reg) and mine in {each[:2] for each in writer.reaching(node)}]
        if readers != [reader] \
                or any(mine in {each[:2] for each in reaching} for reaching in writer.vars.implicit.values()):
            continue    # (read elsewhere too: by a node, or where none says so, a call's argument)
        if not all(is_time(statement) for statement in statements[at + 1:use]):
            continue    # (only the Z80's time in between: what the value reads is as it was, a register's pair too)
        INLINED[id(reader)] = definition.value
        writer.filled.add(id(definition))


INLINED = {}      # id of a register node -> the number of values it holds, written in its place (inline_counts)


def is_time(statement):
    """True for the Z80's time and nothing else (z80_block, z80_cycles)."""
    return isinstance(statement, ir.Effect) and statement.name in ("block", "z80_block", "cycles", "z80_cycles")


def all_statements(writer):
    for block in writer.function.blocks.values():
        yield from block.statements
        if block.end is not None:
            yield block.end


def check(texts):
    """Stops the decompile at an array of memory.STATE_VALUE_ARRAYS the C keeps no pointer into ('texts': the
    functions' C), as the other switches stop where they take nothing."""
    for member in sorted(memory.STATE_VALUE_ARRAYS):
        if not any(f"&{memory.STATE}->{member}[" in text for text in texts):
            raise SystemExit(f"STATE_VALUE_ARRAYS: the C keeps no pointer into {member}")
