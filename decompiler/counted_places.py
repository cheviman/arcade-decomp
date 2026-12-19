"""
Name:        counted_places.py
Description: a count of the state's that the records after it follow, reached by a pointer the code sets at the
             count and moves past it: the count by its name, then the records' start (memory.STATE_COUNTS)
Version:     0.1.0
Created:     03-12-2026
Modified:    03-12-2026
Author:      Sebastian Toyos

The game keeps some arrays of records in a structure right after their count, and the code reaches both with one
register: it sets it at the count, reads or writes the count through it with a post-increment ([R+]), which leaves
it at the first record, and walks the records from there (OutRunners' screen + 510: hit_box_count, then
car_hit_boxes; "movea.b 510[R25], R11; mov.w R0, [R11+]"). As one variable the C would keep a number that is a
place of the screen first and a record after, and no pointer of C is both. The register holds, from its first
definition to the step, a constant place of the structure a context register points at (pointers.CONTEXT_KINDS,
R25 the screen), so the access goes there by that register (screen->hit_box_count) and the step sets the register
at the records' start (R11 = R25 + 514): the same values in the same registers, and the variable is only the
records' pointer. Only where nothing else reads the register in between, in one block, and nothing in between
writes the context register.
"""
from v60 import ir

from . import memory
from . import pointers

USED = set()    # the counts some function reaches so (check)


def places(fields):
    """{(structure, offset): bytes} of memory.STATE_COUNTS' counts ("STRUCT.MEMBER"), by symbols.txt's fields
    ((struct, offset) -> (name, type)); a name that is no field of a width stops the decompile."""
    found = {}
    for entry in sorted(memory.STATE_COUNTS):
        struct, _, member = entry.partition(".")
        spots = [(offset, kind) for (owner, offset), (name, kind, *_rest) in fields.items()
                 if owner == struct and name == member]
        if len(spots) != 1 or spots[0][1] not in ("u8", "s8", "u16", "s16", "u32", "s32"):
            raise SystemExit(f"STATE_COUNTS: {entry} is no field of a structure of symbols.txt with a width")
        offset, kind = spots[0]
        found[(struct, offset)] = int(kind[1:]) // 8
    return found


def reads_register(node, index):
    return any(isinstance(each, ir.Reg) and each.index == index for each in ir.walk(node))


def accessed_at(statement, index, size):
    """True if 'statement' reads register 'index' only as the whole address of one access of 'size' bytes."""
    if isinstance(statement, ir.Store):
        expressions = [statement.address, statement.value]
        through = statement.address == ir.Reg(index) and statement.bits == size * 8 \
            and not reads_register(statement.value, index)
        return through and not any(isinstance(node, ir.Load) and reads_register(node.address, index)
                                   for node in ir.walk(statement.value))
    found = [node for expression in ir.statement_expressions(statement) for node in ir.walk(expression)
             if isinstance(node, ir.Load) and node.address == ir.Reg(index) and node.bits == size * 8]
    if len(found) != 1:
        return False
    count = sum(1 for expression in ir.statement_expressions(statement) for node in ir.walk(expression)
                if isinstance(node, ir.Reg) and node.index == index)
    return count == 1 and not (isinstance(statement, ir.SetReg) and statement.index == index)


def placed(statement, index, value):
    def change(node):
        return value if isinstance(node, ir.Reg) and node.index == index else None
    ir.map_statement(statement, change)


def fold(function, counts):
    """The counts' accesses of the function by their context register, in place (see the notes above); returns
    how many."""
    folded = 0
    for block in function.blocks.values():
        statements = block.statements
        position = 0
        while position < len(statements):
            found = settled(statements, position, counts)
            if found is None:
                position += 1
                continue
            access, step, base, offset, size = found
            USED.add((pointers.CONTEXT_KINDS[base][0], pointers.CONTEXT_KINDS[base][1] + offset))
            index = statements[position].index
            placed(statements[access], index, ir.op("add", (ir.Reg(base), ir.Const(offset, 32)), 32))
            statements[step].value = ir.op("add", (ir.Reg(base), ir.Const(offset + size, 32)), 32)
            del statements[position]
            folded += 1
    return folded


def settled(statements, position, counts):
    """(the access's position, the step's, the context register, the count's offset, its bytes) where statement
    'position' sets a register at a count of 'counts' that the statements after it go through as the notes say."""
    statement = statements[position]
    if not isinstance(statement, ir.SetReg) or not isinstance(statement.value, ir.Op) \
            or statement.value.name != "add" or len(statement.value.args) != 2:
        return None
    base, offset = statement.value.args
    if not isinstance(base, ir.Reg) or not isinstance(offset, ir.Const) or base.index not in pointers.CONTEXT_KINDS:
        return None
    struct, start = pointers.CONTEXT_KINDS[base.index]
    size = counts.get((struct, start + offset.value))
    index = statement.index
    if size is None or index == base.index:
        return None
    access = None
    for later in range(position + 1, len(statements)):
        other = statements[later]
        if isinstance(other, (ir.Call, ir.TailCall, ir.Effect)) \
                or isinstance(other, ir.SetReg) and other.index == base.index:
            return None
        reading = any(reads_register(expression, index) for expression in ir.statement_expressions(other))
        if access is None:
            if reading:
                if not accessed_at(other, index, size):
                    return None
                access = later
            elif isinstance(other, ir.SetReg) and other.index == index:
                return None
            continue
        if not reading:
            if isinstance(other, ir.SetReg) and other.index == index:
                return None
            continue
        if isinstance(other, ir.SetReg) and other.index == index \
                and other.value == ir.op("add", (ir.Reg(index), ir.Const(size, 32)), 32):
            return access, later, base.index, offset.value, size
        return None
    return None


def check(counts):
    """Stops the decompile where a count of memory.STATE_COUNTS is one no function reaches so."""
    for struct, offset in sorted(set(counts) - USED):
        raise SystemExit(f"STATE_COUNTS: no function reaches {struct} + {offset:X} as a count before its records")
