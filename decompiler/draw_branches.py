"""The sprites a function draws across an if and its else as the layer's calls (memory.DRAW_CALLS' "branches" and
"first_pass", step 9, v9e).

OutRunners' road rows (road_row_draw, road_row_pair_draw) write each sprite entry in three places: its first two fields as
one 32-bit store before a branch (the attributes, the image's size in the sprite ROM above them), its height, width, y
and x in both arms of the branch (the halfway copy the mean of the last frame's place and this one's, or this one's), its
image and palette as one 32-bit store after the join (the image's place in the sprite ROM, the palette above it). The
values in the chip's format come from the size step, loaded where it changes and carried round the loop. Here such an
entry is one call of the layer's (memory.DRAW_CALLS[kind]["call"]) in each arm, at the arm's last store of it, with the
values of the stores before the branch and after the join, as draw_calls.py's call for an entry written in one block:
  - a 32-bit store of two fields is two values, its low half and its high half, followed through the definitions;
  - the image's size (a taken member in the high half of the first pair): not passed; the writes that put it there print
    nothing, where every read of the register reads its low half, is such a pair store, or is a write of the register
    that keeps its low half (a mask, an xor with a value of no high half);
  - the image's place (the low half of the last pair): the variable that held it holds the image record, the writes that
    or the palette above it print nothing, and the other reads of the place read the record's member (printed());
  - the palette (the high half of the last pair): the variable the place was or-ed with holds the palette itself (its
    shift left by 16 goes) and is the call's palette;
  - the height and the width lose the image's bits as in one block (draw_calls.strip); a variable that held the width's
    bits or-ed with the screen's bit keeps the screen's bit and is the call's screen argument.

memory.DRAW_CALLS[kind]["first_pass"] = {function: (member, sentinel, (table, lists, length))} says that the function
stores the sentinel into the member before its loop and that, in the loop, a guard stores into the member a value read
from one of the table's lists where the two differ, loading the size step. Checked: those are the member's only stores;
the guard's value is a byte read from a list of the table's links; no list (lists of them, length bytes each, in the
program's data) holds the sentinel. Then a definition reaches a read only along a path where the guard, while the member
still holds the sentinel, takes its arm (FirstPass.reaches: the member's state carried along the blocks, cleared by any
other statement than an assignment or a store elsewhere); the rule reads the definitions so filtered.

What is checked (each stops the decompile): the record's stores are in a block that ends in a branch, in both of its
arms (the same fields), and in the join, whose only ways in are the arms, which go nowhere else; one store of each field,
16 bits wide or a 32-bit store of two; between them only assignments and stores; the values of the stores before the
branch and after the join read no memory, and what they read is not written again before the arm's call, nor after it
before the join's store; an arm's value read from memory has no store between it and the call. (step 9, r9e) The
readers' checks see too what a call takes as a parameter or the function's end returns with no expression
(variables.py's implicit uses, draw_calls.implicit_readers): a value the rule changes, the palette's variable, the
image's place or a register whose high half the call takes so read stops the decompile; a mirror's first xor so read is
no pair, and a taken member's write so read prints."""
from v60 import ir

from . import draw_calls
from . import memory
from . import record_links

used_facts = set()    # functions whose first_pass fact dropped a definition: decompile.py's guard (check_used)
SIMPLE = (ir.SetReg, ir.SetTemp, ir.SetFlag)


def refuse(writer, text):
    raise SystemExit(f"DRAW_CALLS: {writer.function.name}: {text}")


def unwrap(node):
    return draw_calls.unwrap(node)


# ---- the loop's first pass ----

class FirstPass:
    """memory.DRAW_CALLS' first_pass fact for one function, checked on its IR and on the program's data."""

    def __init__(self, writer, spec):
        self.writer = writer
        member_text, self.sentinel, (table, lists, length) = spec
        self.member = draw_calls.member(writer, member_text)
        self.place = {}       # id(statement) -> (label, position)
        self.memo = {}
        blocks = writer.function.blocks
        stores = []
        for label, block in blocks.items():
            for position, statement in enumerate(block.statements + [block.end]):
                self.place[id(statement)] = (label, position)
                if isinstance(statement, ir.Store) and self.is_member_store(statement):
                    stores.append((label, statement))
        sentinel = [one for one in stores if isinstance(unwrap(one[1].value), ir.Const)
                    and unwrap(one[1].value).value == self.sentinel]
        guarded = [one for one in stores if one not in sentinel]
        if len(sentinel) != 1 or len(guarded) != 1:
            refuse(writer, f"first_pass: {member_text} stored {len(sentinel)} times with the sentinel and "
                           f"{len(guarded)} times with another value, not once each")
        self.sentinel_store = sentinel[0][1]
        guard_label, self.guard_store = guarded[0]
        before = [label for label, block in blocks.items() if guard_label in block.successors()]
        if len(before) != 1 or not isinstance(blocks[before[0]].end, ir.Branch):
            refuse(writer, f"first_pass: the store of {member_text} is not in an arm of a branch")
        self.guard = before[0]
        end = blocks[self.guard].end
        condition = end.condition
        if not (isinstance(condition, ir.Op) and condition.name in ("eq", "ne") and len(condition.args) == 2):
            refuse(writer, f"first_pass: the branch before the store of {member_text} compares nothing")
        differ = end.otherwise if condition.name == "eq" else end.target
        if differ != guard_label or end.target == end.otherwise:
            refuse(writer, f"first_pass: the store of {member_text} is not where the branch finds the two differ")
        loads = [arg for arg in map(unwrap, condition.args) if isinstance(arg, ir.Load) and self.is_member_load(arg)]
        values = [arg for arg in map(unwrap, condition.args) if isinstance(arg, ir.Reg)]
        stored = unwrap(self.guard_store.value)
        if len(loads) != 1 or len(values) != 1 or not isinstance(stored, ir.Reg) \
                or stored.index != values[0].index or draw_calls.definitions(writer, stored) \
                != draw_calls.definitions(writer, values[0]):
            refuse(writer, f"first_pass: the branch does not compare {member_text} with the value it stores there")
        for definition in draw_calls.definitions(writer, values[0]):
            assignment = draw_calls.defining(writer, definition)
            value = unwrap(assignment.value) if assignment is not None else None
            if not (isinstance(value, ir.Load) and value.bits == 8 and self.table_byte(value.address, table)):
                refuse(writer, f"first_pass: the value stored into {member_text} is no byte of a list of "
                               f"0x{table:X}'s")
        read32 = writer.emitter.read32
        for number in range(lists):
            start = read32(table + 4 * number) & 0xFFFFFF
            if not memory.program_rom(start) or not memory.program_rom(start + length - 1):
                refuse(writer, f"first_pass: 0x{table:X}'s link {number} leads out of the program's data")
            if any(read32(start + offset) & 0xFF == self.sentinel for offset in range(length)):
                refuse(writer, f"first_pass: 0x{table:X}'s list {number} holds the sentinel 0x{self.sentinel:X}")

    def is_member_store(self, statement):
        field = self.writer.fields.get(id(statement))
        return field is not None and tuple(field[:2]) == self.member

    def is_member_load(self, load):
        field = self.writer.fields.get(id(load))
        return field is not None and tuple(field[:2]) == self.member

    @staticmethod
    def table_byte(address, table):
        """True for list + index, the list read as the table's link: [table + number * 4] + index."""
        if not (isinstance(address, ir.Op) and address.name == "add"):
            return False
        for link in address.args:
            link = unwrap(link)
            if isinstance(link, ir.Load) and link.bits == 32 and isinstance(link.address, ir.Op) \
                    and link.address.name == "add" and any(isinstance(arg, ir.Const) and arg.value == table
                                                           for arg in link.address.args):
                return True
        return False

    def filtered(self, reaching, node):
        """The definitions of 'reaching' that do reach the read 'node' (a Reg) along a feasible way."""
        found = self.writer.vars.use_statement.get(id(node))
        if found is None or len(reaching) < 2:
            return reaching
        statement = found[0]
        kept = frozenset(definition for definition in reaching if self.reaches(definition, statement, node.index))
        if kept != reaching:
            used_facts.add(self.writer.function.name)
        return kept

    def reaches(self, definition, use, register):
        key = (definition, id(use), register)
        if key in self.memo:
            return self.memo[key]
        blocks = self.writer.function.blocks
        if isinstance(definition, tuple) and definition[0] == "def":
            start = self.place.get(definition[1])
            if start is None:
                self.memo[key] = True
                return True
            label, position = start
            position += 1
        else:
            label, position = self.writer.function.entry, 0
        target = self.place.get(id(use))
        if target is None:
            self.memo[key] = True
            return True
        seen = set()
        pending = [(label, position, False)]
        result = False
        while pending and not result:
            label, position, at_sentinel = pending.pop()
            if (label, position, at_sentinel) in seen:
                continue
            seen.add((label, position, at_sentinel))
            block = blocks[label]
            statements = block.statements + [block.end]
            stopped = False
            for at in range(position, len(statements)):
                statement = statements[at]
                if (label, at) == target:
                    result = True
                    break
                if statement is None:
                    continue
                if register in self.writer.vars.statement_defs(statement):
                    stopped = True
                    break
                if statement is self.sentinel_store:
                    at_sentinel = True
                elif not isinstance(statement, SIMPLE + (ir.Store, ir.Goto, ir.Branch)) \
                        or isinstance(statement, ir.Store) and self.is_member_store(statement):
                    at_sentinel = False
            if result or stopped:
                continue
            following = block.successors()
            if label == self.guard and at_sentinel:
                end = block.end
                following = [end.otherwise if end.condition.name == "eq" else end.target]
            for successor in following:
                if successor in blocks:
                    pending.append((successor, 0, at_sentinel))
        self.memo[key] = result
        return result


def first_pass(writer, entry):
    """The function's FirstPass, or None."""
    spec = entry.get("first_pass", {}).get(writer.function.name)
    return FirstPass(writer, spec) if spec is not None else None


# ---- the records across the branch ----

def walk_merged(writer, node, seen=frozenset()):
    """draw_calls.walk_start, through a register two ways set by the same steps from the same start (the arms' ends)."""
    start, walked = draw_calls.walk_start(writer, node)
    if not isinstance(start, frozenset) or not isinstance(node, ir.Reg) or len(start) < 2 or start & seen:
        return start, walked
    results = set()
    for definition in start:
        statement = draw_calls.defining(writer, definition)
        value = statement.value if statement is not None else None
        if not (isinstance(value, ir.Op) and value.name == "add" and isinstance(value.args[0], ir.Reg)
                and value.args[0].index == node.index and isinstance(value.args[1], ir.Const)):
            return start, walked
        inner, steps = walk_merged(writer, value.args[0], seen | start)
        results.add((inner, steps + value.args[1].value))
    if len(results) != 1:
        return start, walked
    inner, steps = next(iter(results))
    return inner, steps + walked


def record_key(writer, access):
    """draw_calls.record_key with walk_merged."""
    field = writer.fields.get(id(access))
    address, constant = access.address, 0
    if isinstance(address, ir.Op) and address.name == "add" and isinstance(address.args[1], ir.Const):
        address, constant = address.args[0], address.args[1].value
    index = field[5].value if len(field) > 5 and isinstance(field[5], ir.Const) else 0
    start, walked = walk_merged(writer, address)
    size = draw_calls.pointers.STRUCTS.get(field[0], 0)
    return start, walked + constant - index * size - field[1], index


def predecessors(blocks):
    found = {label: set() for label in blocks}
    for label, block in blocks.items():
        for successor in block.successors():
            if successor in found:
                found[successor].add(label)
    return found


def names_read(writer, value):
    """The C names of the registers and temporaries 'value' reads."""
    found = set()
    for node in ir.walk(value):
        if isinstance(node, ir.Reg):
            found.add(("reg", writer.vars.use_name(node)))
        elif isinstance(node, ir.Temp):
            found.add(("temp", node.name))
    return found


def written(writer, statement):
    """The C names a statement writes (an assignment's, or the registers a call or an effect leaves)."""
    if isinstance(statement, ir.SetTemp):
        return {("temp", statement.temp.name)}
    if isinstance(statement, ir.SetReg):
        return {("reg", writer.vars.def_name(statement, statement.index))}
    if statement is None:
        return set()
    return {("reg", writer.vars.def_name(statement, index)) for index in writer.vars.statement_defs(statement)}


def check_kept(writer, value, statements, what):
    """Refuses where one of 'statements' writes what 'value' reads."""
    read = names_read(writer, value)
    for statement in statements:
        if written(writer, statement) & read:
            refuse(writer, f"{sorted(written(writer, statement) & read)[0][1]}, read by a record's {what}, is "
                           f"written again before the record's call")


def has_load(value):
    return any(isinstance(node, ir.Load) for node in ir.walk(value))


class Record:
    def __init__(self):
        self.stores = []    # [(label, position, statement, [(offset, half)])]


def halves_of(statement, offset):
    if statement.bits == 16:
        return [(offset, None)]
    if statement.bits == 32:
        return [(offset, "low"), (offset + 2, "high")]
    return None


def plan(writer, kind, entry, found):
    """Works out what the rule does to a function of DRAW_CALLS' branches (draw_calls.plan_kind's other way)."""
    options = draw_calls.options(writer, kind, entry)
    names, offsets = options["names"], options["offsets"]
    blocks = writer.function.blocks
    into = predecessors(blocks)
    records = {}
    for label, block in blocks.items():
        for position, statement in enumerate(block.statements):
            field = writer.fields.get(id(statement)) if isinstance(statement, ir.Store) else None
            if field is None or field[0] != kind:
                continue
            if memory.RECORD_LINKS and record_links.holds_link(writer, statement.value):
                continue    # (a link of the list: record_links.py's)
            covered = halves_of(statement, field[1])
            if covered is None:
                refuse(writer, f"a {kind} record's store {statement.bits} bits wide")
            records.setdefault(record_key(writer, statement), Record()).stores.append(
                (label, position, statement, covered))
    if not records:
        return
    groups = []
    for record in records.values():
        groups += record_calls(writer, kind, record, blocks, into, offsets, names, found)
    take(writer, kind, entry, options, groups, found)
    draw_calls.taken.add((kind, writer.function.name))


def low_xor(statement):
    """(register, the value xor-ed in) of a write of a register's low half alone xor-ed with a value (xor.h):
    (r & 0xFFFF0000) | (uint16_t)(r ^ k); else None."""
    if not isinstance(statement, ir.SetReg):
        return None
    value = statement.value
    if not (isinstance(value, ir.Op) and value.name == "or" and len(value.args) == 2):
        return None
    for kept, low in (value.args, value.args[::-1]):
        if isinstance(kept, ir.Op) and kept.name == "and" and isinstance(kept.args[0], ir.Reg) \
                and kept.args[0].index == statement.index and isinstance(kept.args[1], ir.Const) \
                and kept.args[1].value == 0xFFFF0000 and isinstance(low, ir.Op) and low.name == "zext":
            inner = low.args[0]
            if isinstance(inner, ir.Op) and inner.name == "xor" and len(inner.args) == 2:
                for this, other in (inner.args, inner.args[::-1]):
                    if isinstance(unwrap(this), ir.Reg) and unwrap(this).index == statement.index \
                            and isinstance(unwrap(other), (ir.Reg, ir.Const)):
                        return statement.index, unwrap(other)
    return None


def same_value(writer, first, second):
    if isinstance(first, ir.Const) and isinstance(second, ir.Const):
        return first.value == second.value
    return isinstance(first, ir.Reg) and isinstance(second, ir.Reg) \
        and writer.vars.use_name(first) == writer.vars.use_name(second)


def xor_pairs(writer, kind, statements):
    """{id(first): (first, second, k)} of two writes of a register's low half xor-ed with the same k (road_row_pair_draw's
    mirror bits, flipped for the mirrored item's stores and back): between them only assignments and stores of the
    kind, none of which writes the register or k, and the first read only by those stores and the second. Both print
    nothing; a store of the first's value passes it at the call as the register xor k."""
    uses = draw_calls.uses_of(writer)
    implicit = draw_calls.implicit_readers(writer)
    found = {}
    for at, first in enumerate(statements):
        flipped = low_xor(first)
        if flipped is None:
            continue
        for later in statements[at + 1:]:
            again = low_xor(later)
            if again is not None and again[0] == flipped[0] and same_value(writer, again[1], flipped[1]):
                inside = statements[at + 1:statements.index(later)]
                names = written(writer, first) | names_read(writer, flipped[1])
                readers = uses.get(writer.vars.defined.get((id(first), first.index)), ())
                if writer.vars.defined.get((id(first), first.index)) not in implicit \
                        and all(isinstance(one, SIMPLE) and not written(writer, one) & names
                                or isinstance(one, ir.Store) and writer.fields.get(id(one), (None,))[0] == kind
                                for one in inside) \
                        and all(reader is later or isinstance(reader, ir.Store)
                                and writer.fields.get(id(reader), (None,))[0] == kind for reader, _ in readers):
                    found[id(first)] = (first, later, flipped[1])
                break
            if written(writer, later) & written(writer, first):
                break
    return found


def record_calls(writer, kind, record, blocks, into, offsets, names, found):
    """[(arm label, last store, {offset: (statement, half)})] of one record: the two arms' calls."""
    labels = {label for label, _, _, _ in record.stores}
    heads = [label for label in labels if isinstance(blocks[label].end, ir.Branch)
             and {blocks[label].end.target, blocks[label].end.otherwise} <= labels
             and blocks[label].end.target != blocks[label].end.otherwise]
    arms_of = {}
    for head in heads:
        arms_of[head] = (blocks[head].end.target, blocks[head].end.otherwise)
    if len(heads) != 1:
        refuse(writer, f"a {kind} record's stores in blocks that are no branch, its two arms and their join")
    head = heads[0]
    arms = arms_of[head]
    joins = {tuple(blocks[arm].successors()) for arm in arms}
    if any(into[arm] != {head} for arm in arms) or len(joins) != 1 or len(next(iter(joins))) != 1:
        refuse(writer, f"a {kind} record's branch whose arms are entered otherwise or go to more than one block")
    join = next(iter(joins))[0]
    if into.get(join) != set(arms) or not labels <= {head, join, *arms}:
        refuse(writer, f"a {kind} record's join entered otherwise than from the two arms, or stores elsewhere")
    fields = {label: {} for label in (head, join, *arms)}
    for label, position, statement, covered in record.stores:
        for offset, half in covered:
            if offset in fields[label]:
                refuse(writer, f"a {kind} record's {names.get(offset, offset)} written twice in one block")
            fields[label][offset] = (statement, half, position)
    if set(fields[arms[0]]) != set(fields[arms[1]]) or not fields[arms[0]]:
        refuse(writer, f"a {kind} record's arms write other fields")
    parts = [set(fields[head]), set(fields[arms[0]]), set(fields[join])]
    if sum(len(part) for part in parts) != len(offsets) or set().union(*parts) != set(offsets):
        refuse(writer, f"a {kind} record written by its fields {sorted(set().union(*parts))}, not one store of each "
                       f"of {offsets}")
    pairs = xor_pairs(writer, kind, blocks[head].statements)
    skipped = set()
    for first, second, _ in pairs.values():
        skipped |= {id(first), id(second)}
    calls = []
    for arm in arms:
        values = {}
        statements = blocks[arm].statements
        last_position = max(position for _, _, position in fields[arm].values())
        last = statements[last_position]
        between_arm = statements[:last_position]
        for offset, (statement, half, position) in fields[head].items():
            head_statements = blocks[head].statements
            between(writer, kind, head_statements[min(p for _, _, p in fields[head].values()):])
            if has_load(statement.value):
                refuse(writer, f"a {kind} record's value before the branch read from memory")
            node = unwrap(statement.value)
            flipped = None
            if half and isinstance(node, ir.Reg):
                reaching = draw_calls.definitions(writer, node)
                flipped = next((pair for pair in pairs.values()
                                if reaching == {writer.vars.defined.get((id(pair[0]), pair[0].index))}), None)
            others = [one for one in head_statements[position + 1:] if id(one) not in skipped] if flipped \
                else head_statements[position + 1:]
            check_kept(writer, statement.value, others + between_arm, names[offset])
            if flipped is not None:
                found.quiet |= {id(flipped[0]), id(flipped[1])}
                check_kept(writer, flipped[2], others + between_arm, names[offset])
                if half == "low":
                    half = ("low_xor", flipped[2])
            values[offset] = (statement, half)
        between(writer, kind, statements[min(p for _, _, p in fields[arm].values()):last_position + 1])
        for offset, (statement, half, position) in fields[arm].items():
            check_kept(writer, statement.value, statements[position + 1:last_position], names[offset])
            if has_load(statement.value) and any(isinstance(one, ir.Store) and one is not statement
                                                 for one in statements[position + 1:last_position + 1]
                                                 if writer.fields.get(id(one), (None,))[0] != kind):
                refuse(writer, f"a {kind} record's value read from memory past a store")
            values[offset] = (statement, half)
        for offset, (statement, half, position) in fields[join].items():
            join_statements = blocks[join].statements
            between(writer, kind, join_statements[:position + 1])
            if has_load(statement.value):
                refuse(writer, f"a {kind} record's value after the join read from memory")
            between(writer, kind, statements[last_position + 1:])
            check_kept(writer, statement.value, statements[last_position + 1:] + join_statements[:position],
                       names[offset])
            values[offset] = (statement, half)
        calls.append((arm, last, values))
    return calls


def between(writer, kind, statements):
    for statement in statements:
        if not isinstance(statement, SIMPLE + (ir.Store,)):
            refuse(writer, f"a {kind} record's stores with {type(statement).__name__} between them")


# ---- the values ----

def low_half_read(node, parent):
    """True where 'parent' reads only the low half of 'node' (a register): a truncation or a mask below 0x10000."""
    if not isinstance(parent, ir.Op):
        return False
    if parent.name in ("trunc", "fits") and parent.bits <= 16:
        return True
    return parent.name == "and" and len(parent.args) == 2 and parent.args[0] is node \
        and isinstance(parent.args[1], ir.Const) and parent.args[1].value <= 0xFFFF


def parents(expression):
    """{id(node): its parent} of an expression."""
    found = {}
    for node in ir.walk(expression):
        if isinstance(node, ir.Op):
            for arg in node.args:
                found[id(arg)] = node
        elif isinstance(node, ir.Load):
            found[id(node.address)] = node
    return found


def high_zero(writer, node, seen=frozenset()):
    """True where the high half of 'node' is 0 on every way: a halfword, a constant below 0x10000, a register every
    definition of which is one."""
    node = unwrap(node) if not (isinstance(node, ir.Op) and node.name == "zext") else node
    if isinstance(node, ir.Const):
        return node.value <= 0xFFFF
    if isinstance(node, ir.Op) and node.name == "zext":
        return node.args[0].bits <= 16
    if isinstance(node, ir.Load):
        return node.bits <= 16
    if isinstance(node, ir.Op) and node.name in ("and",) and any(isinstance(arg, ir.Const) and arg.value <= 0xFFFF
                                                                 for arg in node.args):
        return True
    if isinstance(node, ir.Op) and node.name in ("or", "xor"):
        return all(high_zero(writer, arg, seen) for arg in node.args)
    if isinstance(node, (ir.Reg, ir.Temp)):
        found = draw_calls.sources(writer, node)
        return bool(found) and all(key in seen or (assignment is not None
                                                   and high_zero(writer, assignment.value, seen | {key}))
                                   for key, assignment in found)
    return False


def low_zero(writer, node, seen=frozenset()):
    """True where the low half of 'node' is 0 on every way: x << 16, or a register every definition of which is."""
    node = unwrap(node)
    if isinstance(node, ir.Op) and node.name == "shl" and isinstance(node.args[1], ir.Const) \
            and node.args[1].value == 16:
        return True
    if isinstance(node, (ir.Reg, ir.Temp)):
        found = draw_calls.sources(writer, node)
        return bool(found) and all(key in seen or (assignment is not None
                                                   and low_zero(writer, assignment.value, seen | {key}))
                                   for key, assignment in found)
    return False


def high_member(writer, node, wanted, assignments, loads, seen=frozenset()):
    """Follows the high half of a register's value to the member 'wanted': each way it comes is the member's halfword
    shifted in above a mask of the register's low half, or the value before (an xor with a value of no high half).
    'assignments' gets the writes that put the member there, 'loads' the member's reads. Refuses anything else."""
    node = unwrap(node)
    if not isinstance(node, ir.Reg):
        refuse(writer, "a record's taken member in the high half of what is no variable")
    for key, assignment in draw_calls.sources(writer, node):
        if key in seen:
            continue
        if assignment is None or not isinstance(assignment, ir.SetReg) or assignment.index != node.index:
            refuse(writer, "a record's taken member in a high half that comes from what is no write of its variable")
        value = unwrap(assignment.value)
        if low_xor(assignment) is not None:
            same = next(node for node in ir.walk(value) if isinstance(node, ir.Reg) and node.index == assignment.index)
            high_member(writer, same, wanted, assignments, loads, seen | {key})
            continue
        if isinstance(value, ir.Op) and value.name == "or" and len(value.args) == 2:
            for kept, shifted in (value.args, value.args[::-1]):
                kept, shifted = unwrap(kept), unwrap(shifted)
                if isinstance(kept, ir.Op) and kept.name == "and" and isinstance(kept.args[0], ir.Reg) \
                        and kept.args[0].index == node.index and isinstance(kept.args[1], ir.Const) \
                        and kept.args[1].value == 0xFFFF and isinstance(shifted, ir.Op) and shifted.name == "shl" \
                        and isinstance(shifted.args[1], ir.Const) and shifted.args[1].value == 16 \
                        and draw_calls.is_member(writer, shifted.args[0], wanted):
                    assignments[id(assignment)] = assignment
                    loads.append(unwrap(shifted.args[0]))
                    break
            else:
                refuse(writer, "a record's taken member written into the high half otherwise than above a mask of the "
                               "low half")
            continue
        if isinstance(value, ir.Op) and value.name == "xor" and len(value.args) == 2:
            same = [arg for arg in value.args if isinstance(unwrap(arg), ir.Reg) and unwrap(arg).index == node.index]
            other = [arg for arg in value.args if not any(arg is one for one in same)]
            if len(same) == 1 and len(other) == 1 and high_zero(writer, other[0]):
                high_member(writer, same[0], wanted, assignments, loads, seen | {key})
                continue
        refuse(writer, "a record's taken member in a high half some way of which is not the member")


def high_unread(writer, register_node, quiet_writes, pair_stores):
    """Refuses where something reads the high half of the register's values besides the pair stores: every read of
    each of its definitions (and of the definitions that read them, the register's own writes) reads its low half."""
    uses = draw_calls.uses_of(writer)
    implicit = draw_calls.implicit_readers(writer)
    pending = [key for key, _ in draw_calls.sources(writer, register_node)]
    done = set()
    while pending:
        key = pending.pop()
        if key in done:
            continue
        done.add(key)
        if key in implicit:
            refuse(writer, f"a register whose high half the call takes read by a {type(implicit[key]).__name__} (a "
                           f"parameter, a result)")
        for reader, node in uses.get(key, ()):
            if id(reader) in pair_stores:
                continue
            if isinstance(reader, ir.SetReg) and reader.index == register_node.index:
                if id(reader) in quiet_writes:
                    pending.append(writer.vars.defined.get((id(reader), reader.index)))
                    continue
                if low_xor(reader) is not None:
                    pending.append(writer.vars.defined.get((id(reader), reader.index)))
                    continue
                value = unwrap(reader.value)
                if isinstance(value, ir.Op) and value.name == "xor" and any(arg is node or unwrap(arg) is node
                                                                            for arg in value.args) \
                        and all(arg is node or unwrap(arg) is node or high_zero(writer, arg) for arg in value.args):
                    pending.append(writer.vars.defined.get((id(reader), reader.index)))
                    continue
            parent = None
            for expression in ir.statement_expressions(reader):
                parent = parents(expression).get(id(node), parent)
            if parent is None or not low_half_read(node, parent):
                refuse(writer, f"a register whose high half the call takes read whole by "
                               f"{type(reader).__name__}")


class Place:
    """The image's place and the palette above it (a 32-bit pair's two halves), worked out once per register."""

    def __init__(self):
        self.image_writes = {}    # id(the write of the member) -> its Load
        self.quiet = set()        # ids of the writes that or the palette in
        self.names = set()        # the variables that hold the record
        self.palette = None       # the node of the palette's variable (in the write that ors it in)
        self.records = set()


def take_place(writer, node, wanted, place):
    """Follows the low half of 'node' (a register) to the image member 'wanted' and its high half to the palette's
    variable (see the module's notes); fills 'place'."""
    node = unwrap(node)
    if not isinstance(node, ir.Reg):
        refuse(writer, "a record's image and palette written from what is no variable")
    for key, assignment in draw_calls.sources(writer, node):
        if assignment is None or not isinstance(assignment, ir.SetReg) or assignment.index != node.index:
            refuse(writer, "a record's image from a value the function is handed, or through another variable")
        place.names.add(writer.vars.def_name(assignment, assignment.index))
        value = unwrap(assignment.value)
        if draw_calls.is_member(writer, value, wanted):
            place.image_writes[id(assignment)] = value
            place.records.add(draw_calls.record_key(writer, value))
            continue
        if isinstance(value, ir.Op) and value.name == "or" and len(value.args) == 2:
            same = [arg for arg in value.args if isinstance(unwrap(arg), ir.Reg) and unwrap(arg).index == node.index]
            other = [unwrap(arg) for arg in value.args if not any(arg is one for one in same)]
            if len(same) == 1 and len(other) == 1 and isinstance(other[0], (ir.Reg, ir.Temp)) \
                    and low_zero(writer, other[0]):
                if place.palette is not None and writer.vars.use_name(place.palette) != writer.vars.use_name(other[0]):
                    refuse(writer, "a record's palette or-ed in from two variables")
                place.palette = other[0]
                place.quiet.add(id(assignment))
                take_place(writer, same[0], wanted, place)
                continue
        refuse(writer, "a record's image written from what is neither the image member nor it with the palette or-ed "
                       "above")


def palette_values(writer, place, uses):
    """The palette's variable holds the palette: each write x << 16 is x; refuses where it is read otherwise."""
    implicit = draw_calls.implicit_readers(writer)
    for key, assignment in draw_calls.sources(writer, place.palette):
        value = unwrap(assignment.value) if assignment is not None else None
        if not (isinstance(assignment, ir.SetReg) and isinstance(value, ir.Op) and value.name == "shl"
                and isinstance(value.args[1], ir.Const) and value.args[1].value == 16
                and high_zero(writer, value.args[0])):
            refuse(writer, "a record's palette in a variable some write of which is no halfword shifted left by 16")
        if key in implicit:
            refuse(writer, f"a record's palette variable read by a {type(implicit[key]).__name__} (a parameter, a "
                           f"result)")
        for reader, _ in uses.get(key, ()):
            if id(reader) not in place.quiet:
                refuse(writer, "a record's palette variable read by more than the writes that or it in")
        inner = value.args[0]
        assignment.value = inner if inner.bits == 32 else ir.Op("zext", (inner,), 32)


def place_readers(writer, place, register, pair_stores, found):
    """The other reads of the image's place: its low half, read as the record's member (printed())."""
    uses = draw_calls.uses_of(writer)
    keys = set()
    for assignment_id in set(place.image_writes) | place.quiet:
        statement = writer.vars.statement_of(assignment_id)
        keys.add(writer.vars.defined.get((id(statement), register)))
    implicit = draw_calls.implicit_readers(writer)
    for key in keys:
        if key in implicit:
            refuse(writer, f"the image's place read by a {type(implicit[key]).__name__} (a parameter, a result)")
        for reader, node in uses.get(key, ()):
            if id(reader) in pair_stores or id(reader) in place.quiet:
                continue
            parent = None
            for expression in ir.statement_expressions(reader):
                parent = parents(expression).get(id(node), parent)
            if parent is None or not (isinstance(parent, ir.Op) and parent.name in ("trunc", "fits")
                                      and parent.bits == 16):
                refuse(writer, f"the image's place read otherwise than as its halfword by {type(reader).__name__}")
            found.member_reads[id(parent)] = node


def take(writer, kind, entry, options, calls, found):
    """Applies the calls: strips the arms' values, takes the pairs' halves, and records what prints."""
    names = options["names"]
    image_field = options["image_field"]
    wanted_image = options["image"]
    taken_members = options["taken"]
    or_ed = options["or_ed"]
    uses = draw_calls.uses_of(writer)
    changed = {}
    stripped = {}    # id(store), half -> (the value's node, or-ed nodes pulled)
    places = {}      # register -> Place
    high_taken = {}  # id(pair store) -> loads
    pair_stores = {id(statement) for _, _, values in calls for statement, half in values.values() if half}
    image_records = set()
    member_records = []
    for arm, last, values in calls:
        arguments = []
        or_nodes = []
        for offset in options["offsets"]:
            statement, half = values[offset]
            if half is None:
                key = (id(statement), None)
                if key not in stripped:
                    folded = [taken_members[offset]] if offset in taken_members else []
                    pulled = []
                    if offset in taken_members and draw_calls.is_whole_member(writer, statement.value,
                                                                              taken_members[offset]):
                        member_records.extend(draw_calls.member_records(writer, statement.value))
                        found.dropped += draw_calls.chain_nodes(writer, statement.value)
                        stripped[key] = (None, [])
                    else:
                        statement.value = draw_calls.strip(writer, statement, statement.value, folded,
                                                           or_ed.get(offset, []), offset, changed, found,
                                                           member_records, pulled)
                        if len(pulled) != len(or_ed.get(offset, [])):
                            refuse(writer, f"a {kind} record's {names[offset]} with {len(pulled)} values of "
                                           f"DRAW_CALLS' or_ed, not one of each")
                        order = or_ed.get(offset, [])
                        stripped[key] = (statement.value, sorted(pulled, key=lambda item: order.index(item[2])))
                value, pulled = stripped[key]
                if value is None:
                    continue    # (the image record holds it)
                if offset == image_field:
                    refuse(writer, f"a {kind} record's image written apart from its palette")
                arguments.append(("stored", value))
                for node, reader, _ in pulled:
                    kept_to_call(writer, node, reader, last)
                    or_nodes.append(node)
                continue
            node = unwrap(statement.value)
            if half == "low" and offset == image_field:
                register = node.index if isinstance(node, ir.Reg) else None
                if register not in places:
                    places[register] = Place()
                    take_place(writer, node, wanted_image, places[register])
                    if places[register].palette is None:
                        refuse(writer, f"a {kind} record's image with no palette above it")
                image_records |= places[register].records
                arguments.append(("image", node))
            elif half == "high" and offset - 2 == image_field:
                if not isinstance(node, ir.Reg) or node.index not in places:
                    refuse(writer, f"a {kind} record's palette in another store than its image")
                arguments.append(("palette", places[node.index].palette))
            elif half == "high" and offset in taken_members:
                if id(statement) not in high_taken:
                    loads = []
                    writes = {}
                    high_member(writer, node, taken_members[offset], writes, loads)
                    high_taken[id(statement)] = loads
                    found.quiet |= set(writes)
                    high_unread(writer, node, set(writes), pair_stores)
                member_records.extend(draw_calls.record_key(writer, load) for load in high_taken[id(statement)])
            elif half == "high":
                refuse(writer, f"a {kind} record's {names[offset]} in a pair's high half, which the rule takes for "
                               f"the image's size or the palette only")
            elif isinstance(half, tuple):
                arguments.append(("low_xor", (node, half[1])))
            else:
                arguments.append(("low", node))
        found.branch_groups[id(last)] = (kind, record_text_of(writer, last), arguments, or_nodes)
        for statement, half in values.values():
            if statement is not last:
                found.quiet.add(id(statement))
    if len(image_records) != 1 or any(record not in image_records for record in member_records):
        refuse(writer, f"a {kind} record's image members read from another image record than its "
                       f"{entry['image']['member']}")
    for register, place in places.items():
        palette_values(writer, place, uses)
        place_readers(writer, place, register, pair_stores, found)
        for assignment_id, load in place.image_writes.items():
            found.images[assignment_id] = load
        found.quiet |= place.quiet
        for name in place.names:
            found.pointers[name] = wanted_image[0]
    implicit = draw_calls.implicit_readers(writer)
    for statement, offset, _, _ in changed.values():
        if draw_calls.key_of(writer, statement) in implicit:
            refuse(writer, f"a value DRAW_CALLS changes for the {names[offset]} of {kind} records read by a "
                           f"{type(implicit[draw_calls.key_of(writer, statement)]).__name__} (a parameter, a result)")
        for reader, _ in uses.get(draw_calls.key_of(writer, statement), ()):
            if id(reader) not in changed and not (isinstance(reader, ir.Store) and
                                                  writer.fields.get(id(reader), (None, None))[:2] == (kind, offset)):
                refuse(writer, f"a value DRAW_CALLS changes for the {names[offset]} of {kind} records read by more "
                               f"than those")
    quiet_members(writer, found, uses, set(taken_members.values()))


def kept_to_call(writer, node, reader, last):
    """Refuses where an or-ed value the call reads ('node', read by 'reader') may differ at the call ('last'): a value
    read from memory, or a variable written again in between; both in the arm's block."""
    for block in writer.function.blocks.values():
        statements = block.statements
        if any(one is last for one in statements):
            at_last = next(at for at, one in enumerate(statements) if one is last)
            at_reader = next((at for at, one in enumerate(statements) if one is reader), None)
            if at_reader is None or at_reader > at_last:
                refuse(writer, "an or-ed value of DRAW_CALLS read in another block than its record's call")
            if isinstance(node, (ir.Reg, ir.Temp)):
                check_kept(writer, node, statements[at_reader + 1:at_last], "or-ed value")
            elif any(isinstance(one, ir.Store) and writer.fields.get(id(one), (None,))[0] != writer.fields.get(
                    id(last), (None,))[0] for one in statements[at_reader + 1:at_last]):
                refuse(writer, "an or-ed value of DRAW_CALLS read again past a write")
            return
    refuse(writer, "a record's call in no block")


def record_text_of(writer, statement):
    return draw_calls.record_text(writer, statement, statement.address, statement.bits)


def quiet_members(writer, found, uses, members):
    """The writes of a taken image member every read of which a call took: they print nothing."""
    dropped = {id(node) for node in found.dropped}
    implicit = draw_calls.implicit_readers(writer)
    for node in found.dropped:
        for key, assignment in draw_calls.sources(writer, node):
            if not isinstance(assignment, (ir.SetReg, ir.SetTemp)) \
                    or not any(draw_calls.is_member(writer, assignment.value, member) for member in members):
                continue
            if key not in implicit and all(id(read) in dropped for _, read in uses.get(key, ())):
                found.quiet.add(id(assignment))


# ---- the C ----

def store(writer, statement, found):
    """The call at an arm's last store of a record, or None."""
    group = found.branch_groups.get(id(statement))
    if group is None:
        return None
    kind, record, arguments, or_nodes = group
    entry = memory.DRAW_CALLS[kind]
    texts = [record]
    for what, node in arguments:
        if what == "stored":
            texts.append(writer.stored(node, 16))
        elif what == "low":
            texts.append(writer.stored(ir.Op("trunc", (node,), 16), 16))
        elif what == "low_xor":
            texts.append(writer.stored(ir.Op("trunc", (ir.Op("xor", node, 32),), 16), 16))
        elif what == "image":
            text = writer.expr(node)
            if text.startswith("address_of(") and text[11:-1] in found.pointers:
                text = text[11:-1]
            texts.append(text)
        else:
            texts.append(writer.expr(node))
    texts += [writer.expr(node) for node in or_nodes]
    return [f"{entry['call']}({', '.join(texts)});"]


def printed(writer, node):
    """C of a read of the image's place as the record's member (emit.Printer.emit), or None."""
    found = getattr(writer, "draw_plan", None)
    if found is None or not found.member_reads:
        return None
    register = found.member_reads.get(id(node))
    if register is None:
        return None
    text = writer.expr(register)
    if text.startswith("address_of(") and text.endswith(")"):
        text = text[11:-1]
    entry = next(iter(memory.DRAW_CALLS.values()))
    return f"{text}->{entry['image']['member'].partition('.')[2]}"


def check_options(kind, entry):
    """Stops where DRAW_CALLS' branches or first_pass name what is not there (draw_calls.check_options)."""
    branches = entry.get("branches", ())
    for function in branches:
        if function not in entry["functions"]:
            raise SystemExit(f"DRAW_CALLS: {kind}: {function}, a function of its branches, is none of its functions")
    for function, spec in sorted(entry.get("first_pass", {}).items()):
        if function not in branches:
            raise SystemExit(f"DRAW_CALLS: {kind}: {function}'s first_pass is no function of its branches")
        if not (isinstance(spec, tuple) and len(spec) == 3 and isinstance(spec[0], str) and "." in spec[0]
                and isinstance(spec[1], int) and isinstance(spec[2], tuple) and len(spec[2]) == 3
                and all(isinstance(value, int) and value > 0 for value in spec[2])):
            raise SystemExit(f"DRAW_CALLS: {kind}: {function}'s first_pass is no (member, sentinel, (table, lists, "
                             f"length))")


def check_used():
    """Stops where a first_pass fact took no definition away (decompile.py, after the C)."""
    for kind, entry in sorted(memory.DRAW_CALLS.items()):
        for function in sorted(entry.get("first_pass", {})):
            if function not in used_facts:
                raise SystemExit(f"DRAW_CALLS: {function}'s first_pass takes no definition away")
