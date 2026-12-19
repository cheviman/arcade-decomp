"""The sprites the game draws as one call of the layer's each, with plain values (memory.DRAW_CALLS, step 9, v9d).

A sprite of the list is a record of the board's (BOARD_RECORD_ARRAYS: OutRunners' sprite_entry, the sprite chip's 8
words) the draw functions write field by field, from values in the chip's format: the size of the image in the sprite
ROM and the place of the image there are words of the program's record of the image (sprite_size_step: source_size,
rom_offset, and height_bits and width_bits, the place's high bits, which the code ors into the height and the width on
the screen), and the screen's bit is or-ed into the width too. Where a function of the option writes a whole record in
one block, the C writes one call instead (memory.DRAW_CALLS[kind]["call"]: video_sprite), at the record's last store,
with:
  - the record (sprite_entry, &sprite_entry[SPRITE_HALFWAY], copy_entry: the halfway copy is a record of its own, written
    from values of its own, the in-between frame);
  - each field's value in the record's order, but: a field the option's "taken" names whose value is that image member
    read (source_size) is not passed (the image record holds it); a field whose value ors in the image member "taken"
    names (height: height_bits, width: width_bits) is passed without it; the field of the image ("image": rom_offset) is
    the image record itself: the variable that held the member holds the record (a pointer, set where the member was
    read);
  - the values the option's "or_ed" names (width: screen.sprite_screen_bit), taken out of their fields' values, at the
    end, in the option's order.
The PC's back-end (runtime/src/video_devices.c) writes the chip's 8 words back from those, the same words: the state, the
picture and the scenarios stay as they were. The program's image records stay the program's data; only the back-end reads
their words in the chip's format (a port's loader turns them into its own images).

What is checked (each stops the decompile): in a function of the option, every store into a record of the kind is one of
a whole record (one store of each field, all 16 bits wide, in one block); between a record's first and last store only
assignments and the stores of such records; a value that the call takes at the last store is not written again in
between (its variable keeps it), and a value read from memory there is no record of the kind; every image member the
fields' values take is read from the same image record as the image's member, and is in each of them once, on every way
the value comes; a variable that held an or-ed value or an image member is read by nothing else; the or-ed values are
read again at the call only where nothing in between writes. After the C, a function of the option the rule took nothing
in."""
import re

from v60 import ir

from . import draw_branches
from . import draw_handed
from . import split_params
from . import table_calls
from . import memory
from . import pointers

taken = set()    # (kind, function name) the C writes calls in: decompile.py's guard
WRAPS = ("zext", "fits", "trunc")


def refuse(writer, text):
    raise SystemExit(f"DRAW_CALLS: {writer.function.name}: {text}")


def unwrap(node):
    while isinstance(node, ir.Op) and node.name in WRAPS:
        node = node.args[0]
    return node


def member(writer, text):
    """(struct, offset) of "struct.member", or a refusal."""
    struct, _, name = text.partition(".")
    for offset, found in writer.emitter.layouts.names.get(struct, {}).items():
        if found == name:
            return struct, offset
    refuse(writer, f"{text} is no member of symbols.txt's structures")


def field_named(writer, kind, offsets, names, name):
    found = next((offset for offset in offsets if names[offset] == name), None)
    if found is None:
        refuse(writer, f"{name} is no field of {kind}")
    return found


def definitions(writer, node):
    found = writer.vars.uses.get(id(node)) or frozenset()
    fact = getattr(getattr(writer, "draw_plan", None), "first_pass", None)
    return fact.filtered(found, node) if fact is not None and isinstance(node, ir.Reg) else found


def defining(writer, definition):
    """The SetReg of a definition, or None (a parameter, a call's result)."""
    if not (isinstance(definition, tuple) and len(definition) == 3 and definition[0] == "def"):
        return None
    statement = writer.vars.statement_of(definition[1])
    return statement if isinstance(statement, ir.SetReg) and statement.index == definition[2] else None


def temp_setting(writer, temp):
    """The SetTemp of a temporary (each is set once in the function), or None."""
    settings = getattr(writer, "draw_temps", None)
    if settings is None:
        settings = writer.draw_temps = {}
        for block in writer.function.blocks.values():
            for statement in block.statements:
                if isinstance(statement, ir.SetTemp):
                    settings.setdefault(statement.temp.name, []).append(statement)
    found = settings.get(temp.name, [])
    return found[0] if len(found) == 1 else None


def sources(writer, node):
    """[(key, assignment)] of what a Reg or a Temp holds: each definition reaching it with its SetReg or SetTemp (None for
    a parameter or a call's result); [] for anything else."""
    if isinstance(node, ir.Reg):
        return [(definition, defining(writer, definition)) for definition in definitions(writer, node)]
    if isinstance(node, ir.Temp):
        return [(("temp", node.name), temp_setting(writer, node))]
    return []


def key_of(writer, assignment):
    if isinstance(assignment, ir.SetTemp):
        return ("temp", assignment.temp.name)
    return writer.vars.defined.get((id(assignment), assignment.index))


def walk_start(writer, node):
    """(where a register that walks a record by constant steps started, how far it went): the definitions it started
    from (a frozenset, or the one definition that is no step), and the bytes of the steps since."""
    walked = 0
    for _ in range(64):
        if not isinstance(node, ir.Reg):
            return id(node), walked
        found = definitions(writer, node)
        if len(found) != 1:
            return found, walked
        definition = next(iter(found))
        statement = defining(writer, definition)
        value = statement.value if statement is not None else None
        if isinstance(value, ir.Op) and value.name == "add" and isinstance(value.args[0], ir.Reg) \
                and value.args[0].index == node.index and isinstance(value.args[1], ir.Const):
            walked += value.args[1].value
            node = value.args[0]
            continue
        return definition, walked
    return id(node), walked


def record_key(writer, access):
    """Which record an access (a Load or a Store pointers.py places in a record) is in: (where its base started, the
    record's start from there, the record index the access adds)."""
    field = writer.fields.get(id(access))
    address, constant = access.address, 0
    if isinstance(address, ir.Op) and address.name == "add" and isinstance(address.args[1], ir.Const):
        address, constant = address.args[0], address.args[1].value
    index = field[5].value if len(field) > 5 and isinstance(field[5], ir.Const) else 0
    start, walked = walk_start(writer, address)
    size = pointers.STRUCTS.get(field[0], 0)
    return start, walked + constant - index * size - field[1], index


class Plan:
    """What the rule does to one function, worked out once (the function's IR is shared by its writers)."""

    def __init__(self):
        self.groups = {}      # id(a record's last store) -> (kind, [(field offset, store)], or-ed nodes, fields not passed)
        self.quiet = set()    # ids of the other stores and of the assignments that print nothing
        self.images = {}      # id(the first variable's assignment of an image member) -> its Load: the record, a pointer
        self.pointers = {}    # name of a variable that holds an image record -> the image's structure
        self.dropped = []     # Reg and Temp nodes of values the calls took: their variables' assignments go if nothing
        #                       else reads them (drop_unread)
        self.branch_groups = {}    # id(an arm's last store of a record) -> its call (draw_branches.py)
        self.member_reads = {}     # id(a read of the image's place) -> the image record's variable (draw_branches.py)
        self.first_pass = None     # the function's draw_branches.FirstPass, or None


def uses_of(writer):
    """{a definition's key: [(statement, node)]} of the function: what reads each register's definition and each
    temporary."""
    found = {}
    for key, reaching in writer.vars.uses.items():
        place = writer.vars.use_statement.get(key)
        if place is None:
            continue
        for definition in definitions(writer, place[1]):
            found.setdefault(definition, []).append(place)
    for block in writer.function.blocks.values():
        for statement in block.statements + ([block.end] if block.end is not None else []):
            for expression in ir.statement_expressions(statement):
                for node in ir.walk(expression):
                    if isinstance(node, ir.Temp):
                        found.setdefault(("temp", node.name), []).append((statement, node))
    return found


def implicit_readers(writer):
    """{a definition's key: the first statement that reads it with no expression}: a call that takes it as a parameter,
    an end that returns it (variables.py's implicit uses, which uses_of leaves out)."""
    found = {}
    for (statement_id, _index), reaching in writer.vars.implicit.items():
        for definition in reaching:
            found.setdefault(definition, writer.vars.statement_of(statement_id))
    return found


def plan(writer):
    """Works out and applies (once) what memory.DRAW_CALLS does to the writer's function."""
    if not memory.DRAW_CALLS:
        return
    done = getattr(writer.function, "draw_plan", None)
    if done is not None:
        writer.draw_plan = done
        return
    found = writer.draw_plan = Plan()
    for kind, entry in sorted(memory.DRAW_CALLS.items()):
        if writer.function.name in entry.get("branches", ()):
            found.first_pass = draw_branches.first_pass(writer, entry)
            draw_branches.plan(writer, kind, entry, found)    # (written across an if and its else)
        elif writer.function.name in entry["functions"]:
            plan_kind(writer, kind, entry, found)
    if memory.DRAW_HANDED:
        draw_handed.plan(writer, found)    # (a sprite's words a function of the game's hands back)
    writer.function.draw_plan = writer.draw_plan = found


def plan_kind(writer, kind, entry, found):
    names = writer.emitter.layouts.names.get(kind, {})
    offsets = sorted(names)
    image_struct, image_offset = member(writer, entry["image"]["member"])
    image_field = field_named(writer, kind, offsets, names, entry["image"]["field"])
    taken_members = {}
    for field_name, image_member in entry["taken"].items():
        taken_members[field_named(writer, kind, offsets, names, field_name)] = \
            member(writer, f"{image_struct}.{image_member}")
    or_ed = {}
    for field_name, text in entry["or_ed"].items():
        or_ed.setdefault(field_named(writer, kind, offsets, names, field_name), []).append(member(writer, text))
    uses = uses_of(writer)
    changed = {}    # id(an assignment whose value the rule changed) -> (it, the field, what it took, or-ed nodes)
    groups = []
    for block in writer.function.blocks.values():
        records = {}
        for position, statement in enumerate(block.statements):
            field = writer.fields.get(id(statement)) if isinstance(statement, ir.Store) else None
            if field is None or field[0] != kind:
                continue
            records.setdefault(record_key(writer, statement), []).append((position, statement, field[1]))
        if not records:
            continue
        positions = {id(statement): position for position, statement in enumerate(block.statements)}
        stores = {id(statement) for items in records.values() for _, statement, _ in items}
        for items in records.values():
            fields = sorted(offset for _, _, offset in items)
            if fields != offsets or any(statement.bits != 16 for _, statement, _ in items):
                refuse(writer, f"a {kind} record written by its fields {fields}, not one store of each "
                               f"of {offsets} 16 bits wide in one block")
            last = max(items, key=lambda item: item[0])
            for between in block.statements[min(item[0] for item in items):last[0] + 1]:
                if not isinstance(between, (ir.SetReg, ir.SetTemp, ir.SetFlag)) and id(between) not in stores:
                    refuse(writer, f"a {kind} record's stores with {type(between).__name__} between them")
            groups.append((block, positions, items, last[1]))
    for block, positions, items, last in groups:
        by_field = {offset: statement for _, statement, offset in items}
        image_record = None
        taken_records = []
        or_nodes = []
        dropped = set()
        for offset, statement in sorted(by_field.items()):
            if offset == image_field:
                image_record = take_image(writer, kind, statement, (image_struct, image_offset), uses, found, offset)
            elif offset in taken_members and is_whole_member(writer, statement.value, taken_members[offset]):
                # (a field the image record holds whole: not passed)
                taken_records += member_records(writer, statement.value)
                found.dropped += chain_nodes(writer, statement.value)
                dropped.add(offset)
            else:
                folded = [taken_members[offset]] if offset in taken_members else []
                pulled = []
                statement.value = strip(writer, statement, statement.value, folded, or_ed.get(offset, []), offset,
                                        changed, found, taken_records, pulled)
                if len(pulled) != len(or_ed.get(offset, [])):
                    refuse(writer, f"a {kind} record's {names[offset]} with {len(pulled)} values of DRAW_CALLS' "
                                   f"or_ed, not one of each")
                order = or_ed.get(offset, [])
                or_nodes += sorted(pulled, key=lambda item: order.index(item[2]))
        if image_record is None or any(record != image_record for record in taken_records):
            refuse(writer, f"a {kind} record's image members read from another image record than its "
                           f"{entry['image']['member']}")
        for statement in by_field.values():
            for node in ir.walk(statement.value):
                if isinstance(node, (ir.Reg, ir.Temp)):
                    kept(writer, block, positions, statement, last, node)
                elif isinstance(node, ir.Load) and writer.fields.get(id(node), (None,))[0] == kind:
                    refuse(writer, f"a {kind} record's value read from a {kind} record")
        for node, statement, _ in or_nodes:
            if id(statement) not in positions or positions[id(statement)] > positions[id(last)]:
                refuse(writer, "an or-ed value of DRAW_CALLS read in another block than its record's stores")
            if isinstance(node, (ir.Reg, ir.Temp)):
                kept(writer, block, positions, statement, last, node)
            else:
                for between in block.statements[positions[id(statement)] + 1:positions[id(last)]]:
                    if not isinstance(between, (ir.SetReg, ir.SetTemp, ir.SetFlag)) \
                            and writer.fields.get(id(between), (None,))[0] != kind:
                        refuse(writer, "an or-ed value of DRAW_CALLS read again past a write")
        found.groups[id(last)] = (kind, sorted(by_field.items()), [node for node, _, _ in or_nodes], dropped)
        found.quiet |= {id(statement) for statement in by_field.values() if statement is not last}
    implicit = implicit_readers(writer)
    for statement, offset, _, _ in changed.values():
        if key_of(writer, statement) in implicit:
            refuse(writer, f"a value DRAW_CALLS changes for the {names[offset]} of {kind} records read by a "
                           f"{type(implicit[key_of(writer, statement)]).__name__} (a parameter, a result)")
        for reader, _ in uses.get(key_of(writer, statement), ()):
            if id(reader) not in changed and not (isinstance(reader, ir.Store) and
                                                  writer.fields.get(id(reader), (None, None))[:2] == (kind, offset)):
                refuse(writer, f"a value DRAW_CALLS changes for the {names[offset]} of {kind} records read by more "
                               f"than those")
    if groups:
        taken.add((kind, writer.function.name))


def options(writer, kind, entry):
    """What plan_kind works out of an entry of DRAW_CALLS, for draw_branches.plan."""
    names = writer.emitter.layouts.names.get(kind, {})
    offsets = sorted(names)
    image = member(writer, entry["image"]["member"])
    taken_members = {field_named(writer, kind, offsets, names, field_name): member(writer, f"{image[0]}.{image_member}")
                     for field_name, image_member in entry["taken"].items()}
    or_ed = {}
    for field_name, text in entry["or_ed"].items():
        or_ed.setdefault(field_named(writer, kind, offsets, names, field_name), []).append(member(writer, text))
    return {"names": names, "offsets": offsets, "image": image, "taken": taken_members, "or_ed": or_ed,
            "image_field": field_named(writer, kind, offsets, names, entry["image"]["field"])}


def kept(writer, block, positions, statement, last, node):
    """Refuses where the variable of 'node' (read by 'statement') is written again before the record's last store."""
    if isinstance(node, ir.Temp):
        setting = temp_setting(writer, node)
        if setting is not None and id(setting) in positions \
                and positions[id(statement)] < positions[id(setting)] < positions[id(last)]:
            refuse(writer, f"a temporary read by a record's store set again before the record's last store")
        return
    name = writer.vars.use_name(node)
    for between in block.statements[positions[id(statement)] + 1:positions[id(last)]]:
        if isinstance(between, ir.SetReg) and writer.vars.def_name(between, between.index) == name:
            refuse(writer, f"{name}, read by a record's store, is written again before the record's last store")


def is_member(writer, node, wanted):
    node = unwrap(node)
    if not isinstance(node, ir.Load):
        return False
    field = writer.fields.get(id(node))
    return field is not None and (field[0], field[1]) == wanted


def is_whole_member(writer, node, wanted, seen=frozenset()):
    """True where 'node' is the member 'wanted' read, or a variable every definition of which is one."""
    node = unwrap(node)
    if is_member(writer, node, wanted):
        return True
    found = sources(writer, node)
    return bool(found) and all(key not in seen and assignment is not None
                               and is_whole_member(writer, assignment.value, wanted, seen | {key})
                               for key, assignment in found)


def member_records(writer, node, seen=frozenset()):
    """The records the member reads of is_whole_member come from."""
    node = unwrap(node)
    if isinstance(node, ir.Load):
        return [record_key(writer, node)]
    found = []
    for key, assignment in sources(writer, node):
        if key not in seen and assignment is not None:
            found += member_records(writer, assignment.value, seen | {key})
    return found


def chain_nodes(writer, node, seen=frozenset()):
    """The Reg and Temp nodes a value of is_whole_member went through."""
    node = unwrap(node)
    nodes = []
    if isinstance(node, (ir.Reg, ir.Temp)):
        nodes.append(node)
        for key, assignment in sources(writer, node):
            if assignment is not None and key not in seen:
                nodes += chain_nodes(writer, assignment.value, seen | {key})
    return nodes


def strip(writer, owner, node, folded, or_ed, offset, changed, found, records, pulled):
    """'node' (the value 'owner' writes) without the image members 'folded' and the values 'or_ed' or-ed into it, on
    every way it comes: the assignments it reads changed in place. Refuses where one of them is missing."""
    new, seen = strip_value(writer, owner, node, folded, or_ed, offset, changed, found, records, pulled, frozenset())
    wanted = {("image", one) for one in folded} | {("or_ed", one) for one in or_ed}
    if seen != wanted:
        refuse(writer, f"a value of a record's field {offset} with {sorted(seen)} or-ed in, not {sorted(wanted)}")
    return new


def strip_value(writer, owner, node, folded, or_ed, offset, changed, found, records, pulled, seen_keys):
    if isinstance(node, ir.Op) and node.name in WRAPS:
        inner, seen = strip_value(writer, owner, node.args[0], folded, or_ed, offset, changed, found, records, pulled,
                                  seen_keys)
        return ir.Op(node.name, (inner,) + tuple(node.args[1:]), node.bits), seen
    if isinstance(node, ir.Op) and node.name == "or":
        kept_args, seen = [], set()
        before = len(pulled)
        for argument in node.args:
            # (a variable an earlier store's strip changed: its own way, as changed recorded it)
            what = None if any(id(assignment) in changed for _, assignment in sources(writer, unwrap(argument))) \
                else folded_part(writer, argument, folded, or_ed)
            if what is not None:
                if what in seen:
                    refuse(writer, f"{what[1]} or-ed twice into a record's field {offset}")
                seen.add(what)
                if what[0] == "image":
                    records += member_records(writer, argument)
                    found.dropped += chain_nodes(writer, argument)
                else:
                    pulled.append((unwrap(argument), owner, what[1]))
                continue
            inner, inner_seen = strip_value(writer, owner, argument, folded, or_ed, offset, changed, found, records,
                                            pulled, seen_keys)
            held = [what for what in inner_seen if what[0] == "held"]
            if held:
                # (a variable that holds an or-ed value alone: the call reads the variable)
                pulled.append((unwrap(argument), owner, held[0][1]))
                inner_seen = (inner_seen - {held[0]}) | {("or_ed", held[0][1])}
                if seen & inner_seen:
                    refuse(writer, f"{sorted(seen & inner_seen)} or-ed twice into a record's field {offset}")
                seen |= inner_seen
                continue
            if seen & inner_seen:
                refuse(writer, f"{sorted(seen & inner_seen)} or-ed twice into a record's field {offset}")
            seen |= inner_seen
            kept_args.append(inner)
        if not kept_args and len(pulled) == before + 1 and not isinstance(owner, ir.Store) \
                and writer.function.name in branch_functions():
            # (an assignment of the or-ed value with the image's bits: it keeps the or-ed value, draw_branches.py)
            node_held, _, held = pulled.pop()
            return node_held, frozenset((seen - {("or_ed", held)}) | {("held", held)})
        if not kept_args:
            refuse(writer, f"a record's field {offset} written with nothing but what DRAW_CALLS takes out")
        if len(kept_args) == 1:
            return kept_args[0], frozenset(seen)
        return ir.Op("or", tuple(kept_args), node.bits), frozenset(seen)
    if isinstance(node, (ir.Reg, ir.Temp)):
        results = set()
        for key, assignment in sources(writer, node):
            if assignment is None or key in seen_keys:
                results.add(frozenset())
                continue
            if id(assignment) in changed:
                if changed[id(assignment)][1] != offset:
                    refuse(writer, f"a value DRAW_CALLS changes read by two fields of a record")
                results.add(changed[id(assignment)][2])
                pulled += changed[id(assignment)][3]
                continue
            pulled_here = []
            new, seen = strip_value(writer, assignment, assignment.value, folded, or_ed, offset, changed, found,
                                    records, pulled_here, seen_keys | {key})
            if seen:
                assignment.value = new
                changed[id(assignment)] = (assignment, offset, seen, pulled_here)
                left = unwrap(new)
                if isinstance(assignment, ir.SetReg) and isinstance(left, ir.Reg) and left.index == assignment.index:
                    found.quiet.add(id(assignment))    # (x |= what the call takes: nothing left to write)
            pulled += pulled_here
            results.add(seen)
        if len(results) != 1:
            refuse(writer, f"a value of a record's field {offset} with what DRAW_CALLS takes out on some ways only")
        return node, next(iter(results))
    return node, frozenset()


def branch_functions():
    return {function for entry in memory.DRAW_CALLS.values() for function in entry.get("branches", ())}


def folded_part(writer, node, folded, or_ed):
    """("image", member) or ("or_ed", member) where 'node' is that member read, or a variable every definition of
    which is; else None."""
    for kind, members in (("image", folded), ("or_ed", or_ed)):
        for wanted in members:
            if is_whole_member(writer, node, wanted):
                return kind, wanted
    return None


def take_image(writer, kind, statement, wanted, uses, found, offset):
    """The image record's key, where the store writes the image member through variables that only ever hold it (copies,
    a temporary): the first variable's assignment then holds the record, and each variable on the way a pointer to it;
    the temporaries that held the member print nothing."""
    value = unwrap(statement.value)
    chain = {}    # id(an assignment on the way) -> the assignment
    loads = {}    # id(an assignment that reads the member itself) -> the Load

    def follow(node, seen):
        node = unwrap(node)
        found_sources = sources(writer, node)
        if not found_sources:
            refuse(writer, f"a record's image written from what is no {wanted[0]}'s member through a variable")
        for key, assignment in found_sources:
            if assignment is None or key in seen:
                refuse(writer, "a record's image written from a value the function is handed")
            chain[id(assignment)] = assignment
            inner = unwrap(assignment.value)
            if is_member(writer, inner, wanted):
                loads[id(assignment)] = inner
            else:
                follow(inner, seen | {key})

    follow(value, frozenset())
    registers = {id(one): one for one in chain.values() if isinstance(one, ir.SetReg)}
    if not registers:
        refuse(writer, f"a record's image written with no variable to hold the record")
    names = {writer.vars.def_name(one, one.index) for one in registers.values()}
    for block in writer.function.blocks.values():
        for other in block.statements:
            if isinstance(other, ir.SetReg) and id(other) not in chain \
                    and writer.vars.def_name(other, other.index) in names:
                refuse(writer, f"{writer.vars.def_name(other, other.index)}, which holds an image member, written "
                               f"with something else too")
    implicit = implicit_readers(writer)
    for assignment in chain.values():
        if key_of(writer, assignment) in implicit:
            refuse(writer, f"a variable that holds an image member read by a "
                           f"{type(implicit[key_of(writer, assignment)]).__name__} (a parameter, a result)")
        for reader, _ in uses.get(key_of(writer, assignment), ()):
            if id(reader) not in chain and not (isinstance(reader, ir.Store)
                                                and writer.fields.get(id(reader), (None, None))[:2] == (kind, offset)):
                refuse(writer, "a variable that holds an image member read by more than the records' image")
    for key, load in loads.items():
        assignment = chain[key]
        if isinstance(assignment, ir.SetTemp):
            # (a temporary: the variable it is copied into takes the record, written from the member's read)
            readers = [reader for reader, _ in uses.get(key_of(writer, assignment), ())]
            if len(readers) != 1 or id(readers[0]) not in registers \
                    or not isinstance(unwrap(readers[0].value), ir.Temp) \
                    or unwrap(readers[0].value).name != assignment.temp.name:
                refuse(writer, "a temporary that holds an image member read otherwise than into one variable")
            found.quiet.add(key)
            assignment = readers[0]
        found.images[id(assignment)] = load
    for name in names:
        found.pointers[name] = wanted[0]
    records = {record_key(writer, load) for load in loads.values()}
    if len(records) != 1:
        refuse(writer, "a record's image from more than one image record")
    return next(iter(records))


def typed(writer):
    """The writer's pointer variables with the image records' (after pointer_locals)."""
    found = getattr(writer, "draw_plan", None)
    if found is not None:
        writer.local_pointers.update(found.pointers)
    if memory.DRAW_HANDED:
        draw_handed.typed(writer)


def set_reg(writer, statement):
    """The lines of an assignment the rule changes, else None."""
    found = getattr(writer, "draw_plan", None)
    if found is None:
        return None
    if id(statement) in found.quiet:
        return []
    load = found.images.get(id(statement))
    if load is None:
        return None
    name = writer.register_set(statement.index)
    return [f"{name} = {record_text(writer, load, load.address, load.bits)};"]


def set_temp(writer, statement):
    """[] for a temporary the rule leaves out, else None."""
    found = getattr(writer, "draw_plan", None)
    return [] if found is not None and id(statement) in found.quiet else None


def record_text(writer, access, address, bits):
    """C of the record an access (a Store or a Load) reaches a member of: sprite_entry, &sprite_entry[SPRITE_HALFWAY]."""
    field = writer.fields.get(id(access))
    name = writer.emitter.layouts.names.get(field[0], {}).get(field[1])
    pieces = writer.tiling(address, bits, id(access))
    text = pieces[0][2] if pieces else ""
    if name and text.endswith(f"->{name}"):
        return text[:-len(name) - 2]
    if name and text.endswith(f".{name}"):
        return "&" + text[:-len(name) - 1]
    refuse(writer, f"a record's member written or read as {text or 'what has no name'}, no {field[0]}'s {name}")


def store(writer, statement):
    """The lines of a store the rule takes: nothing, or the call at a record's last store; else None."""
    found = getattr(writer, "draw_plan", None)
    if found is None:
        return None
    if id(statement) in found.quiet:
        return []
    handed = draw_handed.store(writer, statement, found) if memory.DRAW_HANDED else None
    if handed is not None:
        return handed
    drawn = draw_branches.store(writer, statement, found)
    if drawn is not None:
        return drawn
    group = found.groups.get(id(statement))
    if group is None:
        return None
    kind, fields, or_nodes, dropped = group
    entry = memory.DRAW_CALLS[kind]
    names = writer.emitter.layouts.names.get(kind, {})
    arguments = [record_text(writer, statement, statement.address, statement.bits)]
    for offset, store_statement in fields:
        if offset in dropped:
            continue    # (the image record holds it)
        if names[offset] == entry["image"]["field"]:
            text = writer.expr(unwrap(store_statement.value))
            if text.startswith("address_of(") and text[11:-1] in found.pointers:
                text = text[11:-1]    # (the record itself, not the board's address it stands for)
            arguments.append(text)
        else:
            arguments.append(writer.stored(store_statement.value, store_statement.bits))
    arguments += [writer.expr(node) for node in or_nodes]
    return [f"{entry['call']}({', '.join(arguments)});"]


def drop_unread(writer, body):
    """'body' without the assignments of the variables whose values the calls took, where no other line names them."""
    found = getattr(writer, "draw_plan", None)
    if found is not None and memory.DRAW_HANDED:
        body = draw_handed.hand_back(writer, body, found)    # (the image record a maker hands back)
    if found is None or not found.dropped:
        return body
    names = set()
    for node in found.dropped:
        name = writer.vars.use_name(node) if isinstance(node, ir.Reg) else writer.temps.get(node.name)
        if name:
            names.add(name)
    body = list(body)
    again = True
    while again:
        again = False
        for name in sorted(names):
            pattern = re.compile(rf"(?<![\w.>]){re.escape(name)}\b")
            naming = [at for at, line in enumerate(body) if pattern.search(line)]
            if not naming or any(not re.fullmatch(rf"{re.escape(name)} (\|)?= [^;]+;", body[at].strip())
                                 for at in naming):
                continue
            if any(at == 0 or not body[at - 1].rstrip().endswith((";", "{")) for at in naming):
                continue
            for at in reversed(naming):
                del body[at]
            again = True
    return body


def check_options():
    """Stops where memory.DRAW_CALLS names what is not there (decompile.py, before the C)."""
    kinds = {block[2] for block in memory.board_record_arrays()} if memory.BOARD_RECORD_ARRAYS else set()
    for kind, entry in sorted(memory.DRAW_CALLS.items()):
        if kind not in kinds:
            raise SystemExit(f"DRAW_CALLS: {kind} is no kind of BOARD_RECORD_ARRAYS")
        if not {"call", "functions", "image", "taken", "or_ed"} <= set(entry) \
                or not set(entry) <= {"call", "functions", "image", "taken", "or_ed", "branches", "first_pass"} \
                or set(entry["image"]) != {"field", "member"}:
            raise SystemExit(f"DRAW_CALLS: {kind}: an entry names its call, functions, image (field, member), taken "
                             f"and or_ed")
        if not entry["call"].isidentifier():
            raise SystemExit(f"DRAW_CALLS: {kind}: the call {entry['call']!r} is no name of the C")
        if not entry["functions"]:
            raise SystemExit(f"DRAW_CALLS: {kind}: no functions")
        struct = entry["image"]["member"].partition(".")[0]
        if struct not in pointers.STRUCTS:
            raise SystemExit(f"DRAW_CALLS: {kind}: the image's structure {struct} is none of symbols.txt's")
        draw_branches.check_options(kind, entry)
    draw_handed.check_options()
    split_params.check_options()
    table_calls.check_options()


def check_used():
    """Stops where a function of memory.DRAW_CALLS had no record the rule took (decompile.py, after the C)."""
    for kind, entry in sorted(memory.DRAW_CALLS.items()):
        for function in entry["functions"]:
            if (kind, function) not in taken:
                raise SystemExit(f"DRAW_CALLS: {function}, a function of {kind}'s, has no record the call takes")
    draw_branches.check_used()
    draw_handed.check_used()
    split_params.check_used()
    table_calls.check_used()
