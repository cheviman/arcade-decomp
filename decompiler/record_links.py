"""The links between records of a board's array the C prints as a layer's calls (memory.RECORD_LINKS, step 9, v9b).

The sprite list is the sprite chip's list of commands: a group of entries ends with a jump on to the group drawn
before it in the same depth layer, whose link (the jump's word) the game keeps in the work RAM (depth_list.head). The
words are the chip's: a jump is 0x8000 and the entry's number, and the halfway copy of the list (BOARD_RECORD_DISTANCES:
SPRITE_HALFWAY entries on) jumps to the copy of the group, the link plus that many entries. In the C those words are
the layer's business, by three calls:
  - a store of a link into a record's first two fields (32 bits: command, and source_size its high half) is the
    record's jump: video_sprite_jump(sprite_entry, layer_head);
  - a store there of the link plus the records of BOARD_RECORD_DISTANCES (a constant, or a variable that only holds
    it: finish_sprite_list's copy_distance) is a halfway copy's jump to the copy of the group:
    video_sprite_copy_jump(&sprite_entry[SPRITE_HALFWAY], layer_head);
  - the link to a record, (number of the record) | 0x8000, is video_sprite_link(record), however it is stored;
  - with the entry's "end" (a call and a word, v9d), a store of that word into a record's first field, 16 bits wide,
    is the record's end of the list: video_sprite_end(&sprites->entries[SPRITE_LIST_1_A]) for 0xFFFF.
A link is a value read from the option's field (depth_list.head) or a variable every definition of which is one. The
PC's back-end (runtime/src/video_devices.c) writes the board's words, so the list and the work RAM's heads are the
same bytes. What stops: a record's first two fields written from a link otherwise, a store of a link of other than 32
bits into them, a link to a record whose number the C does not write as the record's distance from the array's start,
a link stored anywhere but the option's field, the end's word stored into the first field other than 16 bits wide; and,
after the C, a call that takes nothing."""
import re

from v60 import ir

from . import memory
from . import pointers

taken = set()      # ((kind, "jump" / "copy_jump" / "link" / "end")) the C prints: decompile.py's guard


def unwrap(node):
    while isinstance(node, ir.Op) and node.name in ("zext", "fits", "trunc"):
        node = node.args[0]
    return node


def member_of(layouts, struct, offset):
    """(the innermost structure, the member's name) at 'offset' bytes into 'struct', through the structures nested in
    it, or (struct, None)."""
    for _ in range(8):
        for start, (_name, inner, count) in sorted(layouts.nested.get(struct, {}).items()):
            size = pointers.STRUCTS.get(inner, 0)
            if inner is not None and size and start <= offset < start + size * (count or 1):
                struct, offset = inner, (offset - start) % size
                break
        else:
            return struct, layouts.names.get(struct, {}).get(offset)
    return struct, None


def link_field(writer, node):
    """True where 'node' (a Load or a Store) reads or writes the field of memory.RECORD_LINKS' entries ("depth_list.head",
    itself or inside a structure that holds it: text_screen->depth_layers[414].head)."""
    field = writer.fields.get(id(node))
    if field is None or len(field) < 2 or field[0] not in pointers.STRUCTS or not isinstance(field[1], int):
        return False
    found = member_of(writer.emitter.layouts, field[0], field[1])
    return any(found == tuple(entry["field"].split(".", 1)) for entry in memory.RECORD_LINKS.values())


def is_link(writer, node, seen=frozenset()):
    """True where 'node' is a link: a read of the links' field, or a register every definition of which is one."""
    node = unwrap(node)
    if isinstance(node, ir.Load):
        return link_field(writer, node)
    if isinstance(node, ir.Reg):
        definitions = writer.vars.uses.get(id(node))
        if not definitions:
            return False
        for definition in definitions:
            if definition in seen:
                continue
            if not (isinstance(definition, tuple) and len(definition) == 3 and definition[0] == "def"):
                return False
            statement = writer.vars.statement_of(definition[1])
            if not isinstance(statement, ir.SetReg) or statement.index != definition[2] \
                    or not is_link(writer, statement.value, seen | {definition}):
                return False
        return True
    return False


def holds_link(writer, node):
    return any(is_link(writer, sub) for sub in ir.walk(node) if isinstance(sub, (ir.Load, ir.Reg)))


def constant(writer, node, seen=frozenset()):
    """The constant 'node' is, or a register holds by every definition of it, or None."""
    node = unwrap(node)
    if isinstance(node, ir.Const):
        return node.value
    if not isinstance(node, ir.Reg):
        return None
    values = set()
    for definition in writer.vars.uses.get(id(node)) or ():
        if not (isinstance(definition, tuple) and len(definition) == 3 and definition[0] == "def") or definition in seen:
            return None
        statement = writer.vars.statement_of(definition[1])
        if not isinstance(statement, ir.SetReg) or statement.index != definition[2]:
            return None
        values.add(constant(writer, statement.value, seen | {definition}))
    return values.pop() if len(values) == 1 and None not in values else None


def record_text(writer, statement, kind):
    """C of the record whose first field 'statement' writes: sprite_entry, &sprite_entry[SPRITE_HALFWAY]."""
    pieces = writer.tiling(statement.address, statement.bits, id(statement))
    first = writer.emitter.layouts.names.get(kind, {}).get(0)
    text = pieces[0][2] if pieces else ""
    if first and text.endswith(f"->{first}"):
        return text[:-len(first) - 2]
    if first and text.endswith(f".{first}"):
        return "&" + text[:-len(first) - 1]
    raise SystemExit(f"RECORD_LINKS: {writer.function.name}: a jump written into {text or 'what has no name'}, no "
                     f"{kind} record's {first}")


def store(writer, statement, target):
    """The lines of 'statement' (a Store) where memory.RECORD_LINKS makes it a call, else None."""
    if not memory.RECORD_LINKS:
        return None
    value = unwrap(statement.value)
    linked = link_store(writer, statement, target, value)
    if linked is not None:
        return linked
    ended = end_store(writer, statement)
    if ended is not None:
        return ended
    field = writer.fields.get(id(statement))
    if field is None or len(field) < 4 or field[0] not in memory.RECORD_LINKS or field[1] != 0 or field[3] != 0:
        return None
    kind, entry = field[0], memory.RECORD_LINKS[field[0]]
    if not holds_link(writer, statement.value):
        return None
    if statement.bits != 32:
        raise SystemExit(f"RECORD_LINKS: {writer.function.name}: a link written into a {kind} record {statement.bits} "
                         f"bits wide, not as its first two fields")
    if is_link(writer, value):
        taken.add((kind, "jump"))
        return [f"{entry['jump']}({record_text(writer, statement, kind)}, {writer.expr(value)});"]
    distances = memory.BOARD_RECORD_DISTANCES.get(kind, {})
    if isinstance(value, ir.Op) and value.name == "add" and len(value.args) == 2:
        for link, step in (value.args, value.args[::-1]):
            if is_link(writer, link) and constant(writer, step) in distances:
                taken.add((kind, "copy_jump"))
                if isinstance(unwrap(step), ir.Reg):    # (a variable that only holds the distance: drop_steps)
                    writer.__dict__.setdefault("link_step_names", set()).add(writer.expr(unwrap(step)))
                return [f"{entry['copy_jump']}({record_text(writer, statement, kind)}, {writer.expr(unwrap(link))});"]
    raise SystemExit(f"RECORD_LINKS: {writer.function.name}: a {kind} record's first two fields written from a link as "
                     f"neither the link nor the link BOARD_RECORD_DISTANCES' records on")


def end_store(writer, statement):
    """The call of a store of the end's word into a record's first field (the entry's "end"), else None."""
    value = constant(writer, statement.value)
    if value is None:
        return None
    for kind, entry in sorted(memory.RECORD_LINKS.items()):
        if "end" not in entry or value & 0xFFFF != entry["end"][1]:
            continue
        place = first_field_place(writer, statement, kind)
        if place is None:
            continue
        if statement.bits != 16:
            raise SystemExit(f"RECORD_LINKS: {writer.function.name}: the end's word 0x{entry['end'][1]:X} written into a "
                             f"{kind} record {statement.bits} bits wide, not as its first field")
        taken.add((kind, "end"))
        return [f"{entry['end'][0]}({place});"]
    return None


def first_field_place(writer, statement, kind):
    """C of the record of 'kind' whose first field (or first fields, wider) 'statement' writes, by the record's field
    or by the place of an element of its array (sprites->entries[SPRITE_LIST_1_A].command); None for any other."""
    field = writer.fields.get(id(statement))
    pieces = writer.tiling(statement.address, statement.bits, id(statement))
    text = pieces[0][2] if pieces else ""
    if not (field is not None and len(field) >= 4 and field[0] == kind and field[1] == 0 and field[3] == 0):
        block = next((block for block in memory.board_record_arrays() if block[2] == kind), None)
        if block is None or not text.startswith(f"{memory.block_owner(block[0])}->{block[1]}["):
            return None
    first = writer.emitter.layouts.names.get(kind, {}).get(0)
    if first and text.endswith(f".{first}"):
        return "&" + text[:-len(first) - 1]
    if first and text.endswith(f"->{first}"):
        return text[:-len(first) - 2]
    return None


def drop_steps(writer, body):
    """'body' without the assignments of a constant to the variables that only hold a distance of
    BOARD_RECORD_DISTANCES the copies' jumps read (finish_sprite_list's copy_distance = 0x300u), where no other line
    names them: the calls took the distance, and what is left is a store nothing reads."""
    body = list(body)
    for name in sorted(writer.link_step_names):
        pattern = re.compile(rf"(?<![\w.>]){re.escape(name)}\b")
        naming = [at for at, line in enumerate(body) if pattern.search(line)]
        if not naming or any(not re.fullmatch(rf"{re.escape(name)} = (0x[0-9A-F]+|[0-9]+)u;", body[at].strip())
                             for at in naming):
            continue
        if any(at == 0 or not body[at - 1].rstrip().endswith((";", "{"))
               or (body[at - 1].rstrip().endswith("{") and at + 1 < len(body) and body[at + 1].strip() == "}")
               for at in naming):
            continue    # (a statement of its own after an if or a label: left)
        for at in reversed(naming):
            del body[at]
    return body


def link_store(writer, statement, target, value):
    """A store of the link to a record, (number of the record) | 0x8000: the field's assignment from the link's call."""
    if not (isinstance(value, ir.Op) and value.name == "or" and len(value.args) == 2):
        return None
    number, flag = value.args if isinstance(value.args[1], ir.Const) else value.args[::-1]
    if not isinstance(flag, ir.Const) or flag.value != 0x8000:
        return None
    shifted = unwrap(number)
    if not (isinstance(shifted, ir.Op) and shifted.name == "shr" and isinstance(shifted.args[1], ir.Const)):
        return None
    for kind, entry in sorted(memory.RECORD_LINKS.items()):
        block = next((block for block in memory.board_record_arrays() if block[2] == kind), None)
        if block is None or 1 << shifted.args[1].value != pointers.STRUCTS.get(kind):
            continue
        array = f"{memory.block_owner(block[0])}->{block[1]}"
        text = writer.expr(number)
        found = re.fullmatch(rf"\(uint16_t\)\((.+) - {re.escape(array)}\)", text)
        if found is None and array not in text:
            return None    # (a number of something else, flagged)
        if found is None:
            raise SystemExit(f"RECORD_LINKS: {writer.function.name}: a link to {text}, no {kind} record's distance "
                             f"from {array}")
        if not link_field(writer, statement) or target is None or target[0].startswith(("AS", "AT")):
            raise SystemExit(f"RECORD_LINKS: {writer.function.name}: a link to a {kind} record stored into "
                             f"{target[0] if target is not None else 'what has no name'}, not {entry['field']}")
        taken.add((kind, "link"))
        return [f"{target[0]} = {entry['link']}({found.group(1)});"]
    return None


def check_options():
    """Stops where memory.RECORD_LINKS names what is not there (decompile.py, before the C)."""
    kinds = {block[2] for block in memory.board_record_arrays()} if memory.BOARD_RECORD_ARRAYS else set()
    for kind, entry in sorted(memory.RECORD_LINKS.items()):
        if kind not in kinds:
            raise SystemExit(f"RECORD_LINKS: {kind} is no kind of BOARD_RECORD_ARRAYS")
        if set(entry) - {"end"} != {"field", "jump", "copy_jump", "link"}:
            raise SystemExit(f"RECORD_LINKS: {kind}: an entry names its field and its jump, copy_jump and link calls")
        end = entry.get("end", ("end", 0))
        if not (isinstance(end, tuple) and len(end) == 2 and isinstance(end[0], str) and end[0].isidentifier()
                and isinstance(end[1], int) and 0 <= end[1] <= 0xFFFF):
            raise SystemExit(f"RECORD_LINKS: {kind}: the end {end!r} is no (call of the C, word of 16 bits)")
        struct, _, member = entry["field"].partition(".")
        if struct not in pointers.STRUCTS or not member:
            raise SystemExit(f"RECORD_LINKS: {kind}: {entry['field']} is no struct.member of symbols.txt")
        for role in ("jump", "copy_jump", "link"):
            if not entry[role].isidentifier():
                raise SystemExit(f"RECORD_LINKS: {kind}: the {role} call {entry[role]!r} is no name of the C")
        if not memory.BOARD_RECORD_DISTANCES.get(kind):
            raise SystemExit(f"RECORD_LINKS: {kind}: the copies' jumps need its distance in BOARD_RECORD_DISTANCES")


def check_used():
    """Stops where a call of memory.RECORD_LINKS takes nothing of the C (decompile.py, after the C)."""
    for kind, entry in sorted(memory.RECORD_LINKS.items()):
        for role in ("jump", "copy_jump", "link"):
            if (kind, role) not in taken:
                raise SystemExit(f"RECORD_LINKS: {entry[role]}, the {role} call of {kind}, takes nothing")
        if "end" in entry and (kind, "end") not in taken:
            raise SystemExit(f"RECORD_LINKS: {entry['end'][0]}, the end call of {kind}, takes nothing")
