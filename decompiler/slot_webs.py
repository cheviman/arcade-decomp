"""
Description: a stack slot split into one variable per web, the way the registers are (variables.py): the
stores that reach a read together are one web, with the reads they reach. The code keeps a slot for a value
while it needs it and then uses it again for another (an argument's slot that later holds a count, the slot a
loop's float is kept in that the next loop keeps its own in), and the C had one variable for all of them, which
no one name fits. An option (SPLIT) a frontend turns on: off, the IR and the C are what they were.
Version: 0.1
"""
import collections
import re
import threading

from v60 import ir

SPLIT = False       # a frontend that wants its slots split turns it on (tools/decompile.py, the x86's)
STEP = 1 << 32      # a web's own offset: its slot's, less STEP for each web of the slot before it
WRAPPERS = ("zext", "trunc", "fits", "sext")
TAKEN = ("frame_address", "stack_address")      # (stack.py's ops for a slot's address that serves as a value)
DEFAULT = re.compile(r"(stack_[0-9A-F]+)(?:_\d+)?")
COPIES = ("entry", "entries")   # (the labels of the blocks structure.split_loop_entries copies)
LEFT = collections.Counter()    # why a slot of more than one web stays whole: {reason: slots} (split_all)
LOCK = threading.Lock()


def real(function, offset):
    """The offset of the slot whose web 'offset' is ('offset' itself for a slot not split)."""
    found = getattr(function, "slot_real", None)
    return found.get(offset, offset) if found else offset


def occurrences(function):
    """{offset: [(label, position, statement, the slot's nodes it reads, whether it stores to it)]} for every
    statement and block end that reads or writes a slot of the function, in the blocks' order."""
    found = {}
    for label, block in function.blocks.items():
        statements = block.statements + ([block.end] if block.end is not None else [])
        for position, statement in enumerate(statements):
            reads = {}
            for expression in ir.statement_expressions(statement):
                for node in ir.walk(expression):
                    if isinstance(node, ir.Stack):
                        reads.setdefault(node.offset, []).append(node)
            stored = statement.offset if isinstance(statement, ir.SetStack) else None
            for offset in reads.keys() | ({stored} if stored is not None else set()):
                found.setdefault(offset, []).append((label, position, statement, reads.get(offset, []),
                                                     offset == stored))
    return found


def taken(function):
    """The offsets of the slots whose address the function takes (the frame's, stack.py's ops for one that
    serves as a value): each stays one variable, since what it points at is the slot."""
    offsets = set(getattr(function, "frame_addresses", None) or ())
    for block in function.blocks.values():
        for statement in block.statements + ([block.end] if block.end is not None else []):
            for expression in ir.statement_expressions(statement):
                for node in ir.walk(expression):
                    if isinstance(node, ir.Op) and node.name in TAKEN and node.args \
                            and isinstance(node.args[0], ir.Const):
                        value = node.args[0].value & 0xFFFFFFFF
                        offsets.add(value - (1 << 32) if value >= 1 << 31 else value)
    return offsets


def refusals(function, slots):
    """{offset: why the slot cannot be split, or None where it can}: it has to be below the return address, out
    of the frame kept in memory, with no address taken, read and written at one width, sharing no byte with
    another slot."""
    widths = {}
    for offset, uses in slots.items():
        for label, position, statement, nodes, stores in uses:
            for bits in [node.bits for node in nodes] + ([statement.bits] if stores else []):
                widths.setdefault(offset, set()).add(bits)
    frame = getattr(function, "guest_frame", None)
    out = taken(function)
    shared, reach = set(), None     # (reach: the end of the slots so far that goes furthest, and its slot)
    for offset, size in sorted((offset, max(bits) // 8) for offset, bits in widths.items()):
        if reach is not None and offset < reach[0]:
            shared |= {offset, reach[1]}
        if reach is None or offset + size > reach[0]:
            reach = offset + size, offset
    return {offset: "the return address or the caller's" if offset >= 0
            else "in the frame kept in memory" if frame is not None and offset >= frame
            else "its address taken" if offset in out
            else "read or written at two widths" if len(bits) != 1
            else "bytes shared with another slot" if offset in shared else None
            for offset, bits in widths.items()}


def webs(function, offset, uses):
    """The webs of the slot at 'offset': [[its uses]], in the order the function first mentions each. A store
    and the reads it reaches are one web; a read that two stores reach joins them; a read that no store
    reaches (what the slot holds as the function starts) is the web of the start. A store that reads the slot
    (its value worked out from itself: stack_C + 1u) is the web of what it reads, as variables.py keeps an update
    in place in its register's web."""
    blocks = function.blocks
    labels = list(blocks)
    before = {label: [] for label in labels}
    for label in labels:
        for after in blocks[label].successors():
            if after in before:
                before[after].append(label)
    last = {}
    for index, (label, position, statement, nodes, stores) in enumerate(uses):
        if stores:
            last[label] = index     # (the last store of each block: what it leaves)
    out = {label: frozenset({last[label]}) if label in last else frozenset() for label in labels}
    reach_in = {label: frozenset() for label in labels}
    changed = True
    while changed:
        changed = False
        for label in labels:
            came = frozenset().union(*(out[one] for one in before[label]))
            if label == function.entry:
                came |= {-1}     # (the start: what the slot holds as the function starts)
            reach_in[label] = came
            new = frozenset({last[label]}) if label in last else came
            if new != out[label]:
                out[label], changed = new, True
    parent = list(range(len(uses))) + [-1]

    def find(item):
        while parent[item] != item:
            parent[item] = parent[parent[item]]
            item = parent[item]
        return item

    current, block = None, None
    for index, (label, position, statement, nodes, stores) in enumerate(uses):
        if label != block:
            current, block = reach_in[label], label
        if nodes:
            items = sorted(current)
            for item in items:
                parent[find(item)] = find(index)    # (-1, the start, is the list's last item)
        if stores:
            current = frozenset({index})
    # a block structure.split_loop_entries copied, ("entry", ..., LABEL) or ("entries", ..., LABEL), is the same code
    # as LABEL's: each statement of the copy is of its original's web, so that the two stay alike
    at = {(label, position): index for index, (label, position, statement, nodes, stores) in enumerate(uses)}
    for (label, position), index in at.items():
        if isinstance(label, tuple) and label[0] in COPIES and (label[-1], position) in at:
            parent[find(index)] = find(at[label[-1], position])
    groups = {}
    for index in range(len(uses)):
        groups.setdefault(find(index), []).append(uses[index])
    return list(groups.values())


def held(function):
    """The ids of the function's stores to slots and of the slots' nodes its statements read."""
    found = set()
    for block in function.blocks.values():
        for statement in block.statements + ([block.end] if block.end is not None else []):
            if isinstance(statement, ir.SetStack):
                found.add(id(statement))
            for expression in ir.statement_expressions(statement):
                found.update(id(node) for node in ir.walk(expression) if isinstance(node, ir.Stack))
    return found


def split_all(functions, run=None):
    """split() for each function of 'functions' ({entry: function}); 'run' does a piece of work for each entry
    and hands back the results in their order (on threads: scoped.run), one after the other if None. A store or
    a node that two functions hold (one object, put into both) leaves its slot whole in each. The slots split."""
    if not SPLIT:
        return 0
    run = run or (lambda work: [work(entry) for entry in functions])
    owner, foreign = {}, set()
    for entry, ids in zip(functions, run(lambda entry: held(functions[entry]))):
        for key in ids:
            if owner.setdefault(key, id(functions[entry])) != id(functions[entry]):
                foreign.add(key)
    return sum(run(lambda entry: split(functions[entry], foreign)))


def split(function, foreign=frozenset()):
    """Gives each web of each slot that can be split (refusals) an offset of its own, in place: the first
    web keeps the slot's, the others the slot's less STEP, 2 * STEP... The statements and nodes stay the same
    objects (the typing's notes and the writer's find them by id), so a node read in two webs (an expression
    put into two places) leaves its slot whole, and so does one in 'foreign' (another function's too). Notes
    function.slot_real {a web's offset: its slot's} and function.slot_webs {a slot's offset: its webs'
    offsets}. Once for a function; nothing without SPLIT."""
    if not SPLIT or getattr(function, "slot_webs", None) is not None:
        return 0
    function.slot_real, function.slot_webs = {}, {}
    slots = occurrences(function)
    left = collections.Counter()
    for offset, why in sorted(refusals(function, slots).items()):
        if offset >= 0:
            continue
        found = webs(function, offset, slots[offset])
        if len(found) < 2:
            continue
        if why is not None:
            left[why] += 1
            continue
        owner = {}
        for number, web in enumerate(found):
            for label, position, statement, nodes, stores in web:
                for node in nodes:
                    owner.setdefault(id(node), set()).add(number)
        if any(len(numbers) > 1 for numbers in owner.values()) or foreign and (
                owner.keys() & foreign or any(id(statement) in foreign for use in slots[offset]
                                              for label, position, statement, nodes, stores in [use] if stores)):
            left["one node read in two webs" if any(len(numbers) > 1 for numbers in owner.values())
                 else "a node another function holds too"] += 1
            continue    # (one node read in two webs, or another function's too)
        offsets = [offset - number * STEP for number in range(len(found))]
        for web, own in zip(found, offsets):
            for label, position, statement, nodes, stores in web:
                if stores:
                    statement.offset = own
                for node in nodes:
                    object.__setattr__(node, "offset", own)
            function.slot_real[own] = offset
        function.slot_webs[offset] = offsets
    with LOCK:
        LEFT.update(left)
    return len(function.slot_webs)


def silent(writer, offset):
    """True for a web that says nothing of what the slot is: its stores are all constants (a start, a
    default), or nothing reads it."""
    stores, reads = [], False
    for block in writer.function.blocks.values():
        for statement in block.statements + ([block.end] if block.end is not None else []):
            if isinstance(statement, ir.SetStack) and statement.offset == offset:
                stores.append(statement.value)
            reads = reads or any(isinstance(node, ir.Stack) and node.offset == offset
                                 for expression in ir.statement_expressions(statement) for node in ir.walk(expression))
    for index, value in enumerate(stores):
        while isinstance(value, ir.Op) and value.name in WRAPPERS:
            value = value.args[0]
        stores[index] = value
    return not reads or bool(stores) and all(isinstance(value, ir.Const) for value in stores)


def base(name):
    """The name without the number that tells it from another variable's of the same name."""
    found = DEFAULT.fullmatch(name)
    return found.group(1) if found else re.sub(r"_\d+$", "", name)


def named(writer, offset):
    """The C name of the web of a split slot at 'offset' (None for a slot not split). The first time a web of a
    slot is named, all of them are: each by the writer's rules for a slot (a "local" line's name, slot_hint),
    as a slot of its own; the webs that take the same name, or none, are one variable again, and a web that
    says nothing of what the slot is (silent) is the one the other webs name, where they name one (not a register
    kept, saved_REG). Webs of one variable hold the same kind of value: a float and a word stay apart."""
    function = writer.function
    slot = real(function, offset)
    offsets = (getattr(function, "slot_webs", None) or {}).get(slot)
    if offsets is None:
        return None
    if offset in writer.slots:
        return writer.slots[offset]
    from .emit import FunctionWriter     # (emit.py imports this module)
    floats = FunctionWriter.float_slots(writer)

    def kind(web):
        return web in floats, writer.slot_kind(web)

    own = {web: writer.slot_chosen(web) or writer.slot_hint(web) for web in offsets}
    chosen = {}     # web -> its name
    groups = []     # [(base, kind, name)]: the variables the slot's webs are
    for web in offsets:
        name = own[web]
        if name is None:
            continue
        group = next((group for group in groups if group[0] == base(name) and group[1] == kind(web)), None)
        if group is None:
            groups.append((base(name), kind(web), name))
            chosen[web] = name
        else:
            chosen[web] = group[2]
            if name != group[2]:
                getattr(writer.vars, "_taken", set()).discard(name)     # (the number it took: free again)
    named_ = list(groups)
    default = f"stack_{-slot:X}"
    for web in offsets:
        if web in chosen:
            continue
        one = {group[2] for group in named_ if group[1] == kind(web) and not group[2].startswith("saved_")}
        if len(one) == 1 and silent(writer, web):
            chosen[web] = one.pop()
            continue
        group = next((group for group in groups if group[0] == default and group[1] == kind(web)), None)
        if group is None:
            group = (default, kind(web), writer.vars.unused(default))
            groups.append(group)
        chosen[web] = group[2]
    for web, name in chosen.items():
        writer.slots[web] = name
    return chosen[offset]
