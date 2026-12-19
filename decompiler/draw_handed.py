"""A sprite the game draws from the words a function of its own makes and hands back (memory.DRAW_HANDED, step 9, v9g).

A maker (OutRunners' fork_branch_sprite) reads the program's record of an image (sprite_size_step) and hands its one
caller (fork_branch_draw) a sprite's words in its result registers, as the chip has them: each result's low half one
field of the board's record (memory.DRAW_CALLS' kind, sprite_entry), its high half another or nothing, with the image's
members in them (source_size whole, height_bits and width_bits or-ed into the height and the width, rom_offset whole).
The caller stores them into the record field by field, and into its halfway copy clears the first two fields.

The rule changes both: the maker hands back the image record itself, through a parameter of its own put first
(p_sprite_image: the results by pointer stay the last ones, as handed_back.py reads a call), and its results without the
image's members (a result whose low half was the image's member hands back its high half in the low half); the caller
writes each record as DRAW_CALLS' call (video_sprite: the image is the record handed back, a field the image record holds
is not passed, the or-ed values at the end) at the record's first store, and a record whose first two fields it clears
as the option's "none" call (video_sprite_none). The values are the same: the back-end writes the same words.

What is checked (each stops the decompile): in the maker, each result the option names is set once, in a block that
returns, as a halfword or two halves (high << 16 | low) as the option says; the image's field's half is the image's
member read whole, a taken field's half that member whole or or-ed in once (and the field's or-ed value, where it has
one, all that is left), all from one image record a variable of the maker's holds. In the caller, every record of the
kind is written whole in one block (16-bit stores, or 32-bit ones of two fields) or is only its first two fields
cleared; between its stores only assignments and stores of the kind; a 32-bit store is of the result that holds those
two fields, a result read by a 16-bit store is read whole, or or-ed into the field that has an or-ed value; no value is
written between the record's first store and its own store. The maker is called by its caller alone. After the C, a
maker or a caller the rule took nothing in."""
import re

from v60 import ir

from . import memory

taken = set()    # ("maker" or "caller", function name) the rule took something in: check_used


def refuse(writer, text):
    raise SystemExit(f"DRAW_HANDED: {writer.function.name}: {text}")


def caller_entry(name):
    """(the maker's name, its entry) of the option whose caller is 'name', or None."""
    for maker, entry in sorted(memory.DRAW_HANDED.items()):
        if entry["caller"] == name:
            return maker, entry
    return None


def image_struct(entry):
    """The structure of the image record an entry's maker hands back (DRAW_CALLS' image member's)."""
    return memory.DRAW_CALLS[entry["kind"]]["image"]["member"].partition(".")[0]


def parameters(emitter, entry_address):
    """The parameters a function's prototype opens with: a maker's pointer to the image record it hands back."""
    entry = memory.DRAW_HANDED.get(emitter.names.get(entry_address))
    if entry is None:
        return []
    return [f"{emitter.pointer_ctype(image_struct(entry))}*p_{entry['image']}"]


def argument(writer, target_address):
    """The argument a call of a maker opens with (&sprite_image), else None; a maker called by another function than
    its caller stops the decompile."""
    maker = writer.emitter.names.get(target_address)
    entry = memory.DRAW_HANDED.get(maker)
    if entry is None:
        return None
    if writer.function.name != entry["caller"]:
        refuse(writer, f"calls {maker}, a maker of DRAW_HANDED whose caller is {entry['caller']}")
    return f"&{entry['image']}"


def typed(writer):
    """The caller's variable of the image record its maker hands back."""
    found = caller_entry(writer.function.name)
    if found is not None:
        writer.local_pointers[found[1]["image"]] = image_struct(found[1])


def layout(writer, entry):
    """What the kind's entry of DRAW_CALLS says, by field offset: the names, the image's field and member, the taken
    members, the or-ed members (in the entry's order)."""
    from . import draw_calls
    kind = entry["kind"]
    drawn = memory.DRAW_CALLS[kind]
    names = writer.emitter.layouts.names.get(kind, {})
    offsets = sorted(names)
    image = draw_calls.member(writer, drawn["image"]["member"])
    found = {"names": names, "offsets": offsets, "by_name": {name: offset for offset, name in names.items()},
             "image_field": draw_calls.field_named(writer, kind, offsets, names, drawn["image"]["field"]),
             "image": image, "taken": {}, "or_ed": []}
    for field, member_name in drawn["taken"].items():
        found["taken"][draw_calls.field_named(writer, kind, offsets, names, field)] = \
            draw_calls.member(writer, f"{image[0]}.{member_name}")
    for field, text in drawn["or_ed"].items():
        found["or_ed"].append((draw_calls.field_named(writer, kind, offsets, names, field),
                               draw_calls.member(writer, text), text))
    return found


def plan(writer, found):
    """Works out what the option does to the writer's function (draw_calls.plan, once a function), into its Plan."""
    found.handed_lines = {}    # id(a store) -> its lines (a call), the other stores of its record quiet
    found.handback = None      # the maker's variable of the image record, handed back after its assignment
    if writer.function.name in memory.DRAW_HANDED:
        plan_maker(writer, memory.DRAW_HANDED[writer.function.name], found)
    elif caller_entry(writer.function.name) is not None:
        plan_caller(writer, *caller_entry(writer.function.name), found)


def halves(writer, register, value):
    """(low, high) of a result's value: two halves (high << 16 | low, either way round), or a halfword (high None)."""
    from . import draw_calls
    if isinstance(value, ir.Op) and value.name == "or" and len(value.args) == 2:
        for high_at in (0, 1):
            shifted = draw_calls.unwrap(value.args[high_at])
            if isinstance(shifted, ir.Op) and shifted.name == "shl" and isinstance(shifted.args[1], ir.Const) \
                    and shifted.args[1].value == 16:
                return value.args[1 - high_at], shifted.args[0]
    if isinstance(value, ir.Op) and value.name == "zext" and value.args[0].bits <= 16:
        return value, None
    refuse(writer, f"R{register}'s value is no halfword nor two halves")


def plan_maker(writer, entry, found):
    """The maker's results without the image's members, and the variable of the image record it hands back."""
    from . import draw_calls
    shape = layout(writer, entry)
    or_ed = {offset: member for offset, member, _text in shape["or_ed"]}
    changed, records = {}, []
    for register, fields in sorted(entry["results"].items()):
        settings = [(block, statement) for block in writer.function.blocks.values() for statement in block.statements
                    if isinstance(statement, ir.SetReg) and statement.index == register]
        if len(settings) != 1:
            refuse(writer, f"R{register}, a result of the sprite's words, set {len(settings)} times, not once")
        block, statement = settings[0]
        if not isinstance(block.end, ir.Return):
            refuse(writer, f"R{register}, a result of the sprite's words, set in a block that does not return")
        low, high = halves(writer, register, statement.value)
        if (high is None) != (fields[1] is None):
            refuse(writer, f"R{register}'s halves are not {fields}")
        kept = []
        for name, half in ((fields[0], low), (fields[1], high)):
            if half is None:
                continue
            offset = shape["by_name"].get(name)
            if offset is None:
                refuse(writer, f"R{register}'s {name} is no field of {entry['kind']}'s")
            if offset == shape["image_field"]:
                if not draw_calls.is_whole_member(writer, half, shape["image"]):
                    refuse(writer, f"R{register}'s {name}, the image's field, from what is no image member read whole")
                records += draw_calls.member_records(writer, half)
                found.dropped += draw_calls.chain_nodes(writer, half)
                continue
            if offset in shape["taken"]:
                member = shape["taken"][offset]
                if name in entry["held"]:
                    if not draw_calls.is_whole_member(writer, half, member):
                        refuse(writer, f"R{register}'s {name}, which the image record holds, from what is not its "
                                       f"member read whole")
                    records += draw_calls.member_records(writer, half)
                    found.dropped += draw_calls.chain_nodes(writer, half)
                    continue
                half = draw_calls.strip(writer, statement, half, [member], [], offset, changed, found, records, [])
                if offset in or_ed and not draw_calls.is_whole_member(writer, half, or_ed[offset]):
                    refuse(writer, f"R{register}'s {name} holds more than its or-ed value once the image's member is "
                                   f"out")
            kept.append(half)
        if len(kept) != 1:
            refuse(writer, f"R{register} keeps {len(kept)} halves, not one, once the image's members are out")
        statement.value = kept[0] if kept[0].bits == 32 else ir.Op("zext", (kept[0],), 32)
    if len(set(records)) != 1:
        refuse(writer, f"the sprite's words read from {len(set(records))} image records, not one")
    start = records[0][0]
    assignment = draw_calls.defining(writer, start) if not isinstance(start, (int, frozenset)) else None
    if not isinstance(assignment, ir.SetReg):
        refuse(writer, "the image record is held by no variable of the maker's")
    found.handback = writer.vars.def_name(assignment, assignment.index)
    taken.add(("maker", writer.function.name))


def result_of(node, results):
    """The result register a value reads whole (through wraps), or None."""
    from . import draw_calls
    inner = draw_calls.unwrap(node)
    return inner.index if isinstance(inner, ir.Reg) and inner.index in results else None


def plan_caller(writer, maker, entry, found):
    """Each record of the kind the caller writes from the maker's results as the layer's call, at its first store."""
    from . import draw_calls
    kind, results = entry["kind"], entry["results"]
    shape = layout(writer, entry)
    names, offsets = shape["names"], shape["offsets"]
    held = {shape["by_name"][name] for name in entry["held"]}    # (the image record holds them: not passed)
    or_ed = {offset: text for offset, _member, text in shape["or_ed"]}
    for block in writer.function.blocks.values():
        records = {}
        for position, statement in enumerate(block.statements):
            field = writer.fields.get(id(statement)) if isinstance(statement, ir.Store) else None
            if field is not None and field[0] == kind:
                records.setdefault(draw_calls.record_key(writer, statement), []).append((position, statement, field[1]))
        for items in records.values():
            covered = []
            for _position, statement, offset in items:
                if statement.bits not in (16, 32):
                    refuse(writer, f"a {kind} record's store {statement.bits} bits wide")
                covered += [offset] if statement.bits == 16 else [offset, offset + 2]
            for offset in set(covered):
                if covered.count(offset) > 1:
                    refuse(writer, f"a {kind} record's {names.get(offset, offset)} written twice")
            first = min(items, key=lambda item: item[0])
            if len(items) == 1 and first[1].bits == 32 and first[2] == 0 \
                    and isinstance(draw_calls.unwrap(first[1].value), ir.Const) and first[1].value.value == 0:
                record = draw_calls.record_text(writer, first[1], first[1].address, first[1].bits)
                found.handed_lines[id(first[1])] = [f"{entry['none']}({record});"]
                continue
            if not any(isinstance(node, ir.Reg) and node.index in results
                       for _position, statement, _offset in items for node in ir.walk(statement.value)):
                continue    # (a record that reads none of the results is another rule's: the list's jump)
            if sorted(covered) != offsets:
                refuse(writer, f"a {kind} record written by {sorted(covered)}, neither whole nor its first two fields "
                               f"cleared")
            last = max(item[0] for item in items)
            stores = {id(statement) for _position, statement, _offset in items}
            for between in block.statements[first[0]:last + 1]:
                if not isinstance(between, (ir.SetReg, ir.SetTemp, ir.SetFlag)) and id(between) not in stores:
                    refuse(writer, f"a {kind} record's stores with {type(between).__name__} between them")
            values, or_nodes = {}, {}    # offset -> (the node the call passes, its store's position)
            for position, statement, offset in items:
                value = statement.value
                if statement.bits == 32:
                    register = result_of(value, results)
                    if register is None or results[register] != (names[offset], names[offset + 2]):
                        refuse(writer, f"a {kind} record's {names[offset]} and {names[offset + 2]} from what is no "
                                       f"result of {maker}'s that holds them")
                    # (the high field's value: the maker hands it back in the low half once its low half is out)
                    values[offset] = values[offset + 2] = (ir.Op("trunc", (value,), 16), position)
                    continue
                reads = {node.index for node in ir.walk(value) if isinstance(node, ir.Reg) and node.index in results}
                if not reads:
                    values[offset] = (value, position)
                    continue
                register = result_of(value, results)
                if register is not None and results[register][0] == names[offset]:
                    values[offset] = (value, position)
                    continue
                inner = draw_calls.unwrap(value)
                if offset in or_ed and isinstance(inner, ir.Op) and inner.name == "or":
                    from_result = [arg for arg in inner.args if result_of(arg, results) is not None
                                   and results[result_of(arg, results)][0] == names[offset]]
                    others = [arg for arg in inner.args if not any(arg is one for one in from_result)]
                    if len(from_result) == 1 and others and not any(
                            isinstance(node, ir.Reg) and node.index in results for arg in others for node in ir.walk(arg)):
                        values[offset] = (others[0] if len(others) == 1 else ir.Op("or", tuple(others), 16), position)
                        or_nodes[offset] = (from_result[0], position)
                        continue
                refuse(writer, f"a {kind} record's {names[offset]} reads a result of {maker}'s otherwise than whole")
            for offset in or_ed:
                if offset not in or_nodes:
                    refuse(writer, f"a {kind} record's {names[offset]} with no {or_ed[offset]} from {maker}")
            for node, position in list(values.values()) + list(or_nodes.values()):
                for read in ir.walk(node):
                    for between in block.statements[first[0] + 1:position]:
                        if isinstance(read, ir.Reg) and isinstance(between, ir.SetReg) \
                                and writer.vars.def_name(between, between.index) == writer.vars.use_name(read) \
                                or isinstance(read, ir.Temp) and isinstance(between, ir.SetTemp) \
                                and between.temp.name == read.name:
                            refuse(writer, f"{writer.vars.use_name(read) if isinstance(read, ir.Reg) else read.name}, "
                                           f"read by a record's store, is written between the record's first store "
                                           f"and that store")
            arguments = [draw_calls.record_text(writer, first[1], first[1].address, first[1].bits)]
            for offset in offsets:
                if offset == shape["image_field"]:
                    arguments.append(entry["image"])
                elif offset not in held:
                    arguments.append(writer.stored(values[offset][0], 16))
            arguments += [writer.stored(or_nodes[offset][0], 16) for offset, _member, _text in shape["or_ed"]]
            found.handed_lines[id(first[1])] = [f"{memory.DRAW_CALLS[kind]['call']}({', '.join(arguments)});"]
            found.quiet |= {id(statement) for _position, statement, _offset in items if statement is not first[1]}
            taken.add(("caller", writer.function.name))


def store(writer, statement, found):
    """The lines of a store the rule takes (a call), else None (draw_calls.store)."""
    return getattr(found, "handed_lines", {}).get(id(statement))


def hand_back(writer, body, found):
    """A maker's body with the image record handed back right after its variable's one assignment
    (*p_sprite_image = size_step;)."""
    name = getattr(found, "handback", None)
    if name is None:
        return body
    entry = memory.DRAW_HANDED[writer.function.name]
    pattern = re.compile(rf"(\s*){re.escape(name)} = [^;]+;")
    at = [index for index, line in enumerate(body) if pattern.fullmatch(line)]
    if len(at) != 1:
        refuse(writer, f"the image record's variable {name} assigned {len(at)} times in the C, not once")
    indent = pattern.fullmatch(body[at[0]]).group(1)
    return body[:at[0] + 1] + [f"{indent}*p_{entry['image']} = {name};"] + body[at[0] + 1:]


def check_options():
    """Stops where memory.DRAW_HANDED is not of its shape (draw_calls.check_options, before the C)."""
    for maker, entry in sorted(memory.DRAW_HANDED.items()):
        if not isinstance(entry, dict) or set(entry) != {"kind", "caller", "image", "none", "results", "held"}:
            raise SystemExit(f"DRAW_HANDED: {maker}: an entry names its kind, caller, image, none, results and held")
        if entry["kind"] not in memory.DRAW_CALLS:
            raise SystemExit(f"DRAW_HANDED: {maker}: {entry['kind']} is no kind of DRAW_CALLS")
        for key in ("caller", "image", "none"):
            if not isinstance(entry[key], str) or not entry[key].isidentifier():
                raise SystemExit(f"DRAW_HANDED: {maker}: its {key} {entry[key]!r} is no name of the C")
        if entry["caller"] == maker:
            raise SystemExit(f"DRAW_HANDED: {maker}: its own caller")
        results = entry["results"]
        if not isinstance(results, dict) or not results or not all(
                isinstance(register, int) and 0 <= register < 29 and isinstance(fields, tuple) and len(fields) == 2
                and isinstance(fields[0], str) and (fields[1] is None or isinstance(fields[1], str))
                for register, fields in results.items()):
            raise SystemExit(f"DRAW_HANDED: {maker}: its results are no registers of the CPU's -> (the field of the low "
                             f"half, the field of the high half or None)")
        named = {name for fields in entry["results"].values() if isinstance(fields, tuple) for name in fields}
        if not isinstance(entry["held"], tuple) or not set(entry["held"]) <= named \
                or not set(entry["held"]) <= set(memory.DRAW_CALLS[entry["kind"]]["taken"]):
            raise SystemExit(f"DRAW_HANDED: {maker}: its held fields {entry['held']!r} are not fields its results name "
                             f"that DRAW_CALLS' image record holds")
    callers = [entry["caller"] for entry in memory.DRAW_HANDED.values()]
    if len(set(callers)) != len(callers) or set(callers) & set(memory.DRAW_HANDED):
        raise SystemExit("DRAW_HANDED: a caller of two makers, or a maker that is a caller")


def check_used():
    """Stops where a maker or a caller of memory.DRAW_HANDED had nothing the rule took (after the C)."""
    for maker, entry in sorted(memory.DRAW_HANDED.items()):
        for role, name in (("maker", maker), ("caller", entry["caller"])):
            if (role, name) not in taken:
                raise SystemExit(f"DRAW_HANDED: {name}, the {role} of the option's {maker}, has nothing the rule takes")
