"""Records of a structure of RAM_FIELDS that live inside the records of another structure that has a host part,
as members of it, each an array of them or one alone (memory.HELD_RECORDS: OutRunners' car_hit_box, the screen's
eight car_hit_boxes and its player_car_hit_box): their host parts are members of the holder's host part of the
same names, the holder's projection projects them and makes them again, and host_of finds one by its place in a
holder's record. The core asks for nothing of the bytes: a held record's links are its own RAM fields, written
and read where they are as any structure's (ram_link_address and ram_link, which take the host's values and give
the record's at their C widths), so the C is the same on either byte order.

What it refuses: a structure that is no structure of RAM_FIELDS, or a holder that is none (with no host part to
keep the held ones); a held record of the state that is not one of its holder's members, or a member that is no
array of one dimension and no single record; holders whose records hold them by different members; a held
structure that is held by an array alone or by another rule already (memory.BOARD_LINK_PAGES,
STATE_LOW_LINK_ARRAYS: their own); an option that holds nothing."""
from decompiler import memory
from decompiler import pointers


def stop(message):
    raise SystemExit(f"HELD_RECORDS: {message}")


def hold(emitter, struct, found):
    """Keeps where the state holds the records of a held structure (its places, from the state's roots: the C text
    of each and the counts of the loops that lead to it), for members() once the holders' places are known."""
    if not hasattr(emitter, "held_found"):
        emitter.held_found = {}
        emitter.held_members = {}
    emitter.held_found[struct] = found


def members(emitter, record_structs, record_places):
    """Works out each held structure's members in its holder (emitter.held_members: struct -> (holder, [(member,
    count or None)])) from the places hold() kept, and checks them; returns the held structures."""
    found_of = getattr(emitter, "held_found", {})
    if not hasattr(emitter, "held_members"):
        emitter.held_members = {}
    for struct, holder in sorted(memory.HELD_RECORDS.items()):
        if struct not in record_structs:
            stop(f"{struct} is no structure of RAM_FIELDS")
        if holder not in record_structs or holder in memory.HELD_RECORDS:
            stop(f"{holder} has no host part of its own to hold {struct}'s")
        if struct not in found_of:
            stop(f"{struct} is held by another rule")
        holder_places = record_places.get(holder) or []
        if not holder_places:
            stop(f"{holder} has no host part of its own to hold {struct}'s")
        by_holder = {}
        for text, loops in found_of[struct]:
            owner = next((place for place in holder_places if text.startswith(place + ".")), None)
            if owner is None:
                stop(f"{text} is no member of a struct {holder}")
            member = text[len(owner) + 1:]
            if member.endswith("[index]") and len(loops) == 1 and member.count("[") == 1:
                held = (member[:-len("[index]")], loops[0])
            elif not loops and "[" not in member and "." not in member:
                held = (member, None)
            else:
                stop(f"{text}: {member} is no array of one dimension and no single record")
            by_holder.setdefault(owner, []).append(held)
        lists = {tuple(sorted(each, key=lambda m: m[0])) for each in by_holder.values()}
        if len(lists) != 1 or set(by_holder) != set(holder_places):
            stop(f"the records of {holder} hold {struct}'s by different members")
        held = list(lists.pop())
        if all(count is not None for _member, count in held) and len(held) == 1:
            stop(f"{struct} is held by an array alone (memory.BOARD_LINK_PAGES' or STATE_LOW_LINK_ARRAYS' own)")
        emitter.held_members[struct] = (holder, held)
    return set(emitter.held_members)


def host_lines(emitter, holder):
    """The host part members of the structures a holder's records hold: one host part each, of the member's name."""
    lines = []
    for struct, (owner, held) in sorted(getattr(emitter, "held_members", {}).items()):
        if owner == holder:
            for member, count in held:
                lines.append(f"\tstruct {struct}_host {member}" + (f"[0x{count:X}];" if count is not None else ";"))
    return lines


def walk_lines(emitter, holder, function):
    """The holder's project or unproject lines for the records it holds ('project' or 'unproject')."""
    lines = []
    for struct, (owner, held) in sorted(getattr(emitter, "held_members", {}).items()):
        if owner != holder:
            continue
        for member, count in held:
            if count is None:
                lines.append(f"\t{struct}_{function}(&record->{member}, &host->{member});")
            else:
                lines.append(f"\tfor (size_t index = 0; index < 0x{count:X}; index++)")
                lines.append(f"\t\t{struct}_{function}(&record->{member}[index], &host->{member}[index]);")
    return lines


def host_of_lines(emitter, struct, record_places, host):
    """STRUCT_host's lines for a held structure: its record's place in one of its holder's records."""
    owner, held = emitter.held_members[struct]
    lines = []
    for text in record_places[owner]:
        host_text = f"{host}->{text.partition('->')[2].replace('.', '_')}"
        for member, count in held:
            if count is None:
                lines.append(f"\tif ({struct} == &{text}.{member})")
                lines.append(f"\t\treturn &{host_text}.{member};")
            else:
                lines.append(f"\tif ({struct} >= {text}.{member} && {struct} < {text}.{member} + 0x{count:X})")
                lines.append(f"\t\treturn &{host_text}.{member}[{struct} - {text}.{member}];")
    return lines


TAKEN = set()


def link_param_kind(kind):
    """True for a structure of the state memory.STATE_LINK_PARAM_KINDS names: a parameter of its kind that the function
    neither reads through nor moves is a C pointer (state_signatures, as memory.ROM_PARAM_KINDS' records)."""
    if kind not in memory.STATE_LINK_PARAM_KINDS:
        return False
    if kind not in pointers.STRUCTS or kind in pointers.ROM_STRUCTS or kind in pointers.BOARD_STRUCTS:
        raise SystemExit(f"STATE_LINK_PARAM_KINDS: {kind} is no structure of the state")
    return True


def link_param_taken(kind):
    """Notes that a parameter of a kind of memory.STATE_LINK_PARAM_KINDS became a pointer (for check_link_params)."""
    if kind in memory.STATE_LINK_PARAM_KINDS:
        TAKEN.add(kind)


def check_link_params():
    """Stops where a kind of memory.STATE_LINK_PARAM_KINDS made no parameter a pointer: nothing for it to do."""
    for kind in sorted(memory.STATE_LINK_PARAM_KINDS):
        if kind not in pointers.STRUCTS or kind in pointers.ROM_STRUCTS or kind in pointers.BOARD_STRUCTS:
            raise SystemExit(f"STATE_LINK_PARAM_KINDS: {kind} is no structure of the state")
        if kind not in TAKEN:
            raise SystemExit(f"STATE_LINK_PARAM_KINDS: no parameter of a {kind} is left to it")


def check_offsets(emitter):
    """Stops where an entry of memory.RAM_FIELDS_HALFWORD_OFFSETS is no RAM field, or one whose link sits at a
    multiple of 4 already (it needs nothing of the option)."""
    for entry in sorted(memory.RAM_FIELDS_HALFWORD_OFFSETS):
        struct, _dot, member = entry.partition(".")
        if entry not in memory.RAM_FIELDS or struct not in emitter.layouts.names:
            raise SystemExit(f"RAM_FIELDS_HALFWORD_OFFSETS: {entry} is no field of RAM_FIELDS")
        offset = next((off for off, name in emitter.layouts.names[struct].items() if name == member), None)
        if offset is None or offset % 4 != 2:
            raise SystemExit(f"RAM_FIELDS_HALFWORD_OFFSETS: {entry} is no link 2 bytes past a multiple of 4")


RESULTS_USED = set()


def result_kind(writer, statement, index):
    """The kind, one memory.STATE_RESULT_LOCALS names, of the pointer the call 'statement' returns in register 'index'
    (its callee's result, Emitter.result_structs); None for any other."""
    if not memory.STATE_RESULT_LOCALS or type(statement).__name__ != "Call" or statement.target is None:
        return None
    target = writer.emitter.resolve(statement.target & 0xFFFFFF, getattr(statement, "entry", None))[0]
    kind = writer.emitter.result_structs.get(target)
    if (writer.function.name, kind) not in memory.STATE_RESULT_LOCALS or writer.emitter.returned(target) != ("r", index):
        return None
    return kind


def result_locals(writer, results, kinds, others, definitions):
    """{name: kind} of the function's own variables every definition of which is a call result_kind types, of one
    kind, that the function neither reads through (pointer_locals' kinds), nor moves, nor sets otherwise."""
    found = {}
    for name, its_kinds in sorted(results.items()):
        if name in kinds or name in others or name in definitions or len(its_kinds) != 1:
            continue
        found[name] = next(iter(its_kinds))
        RESULTS_USED.add((writer.function.name, found[name]))
    return found


def check_results():
    """Stops where a kind of memory.STATE_RESULT_LOCALS is no structure of the state, or typed no variable of its
    function's."""
    for function, kind in sorted(memory.STATE_RESULT_LOCALS):
        if kind not in pointers.STRUCTS or kind in pointers.ROM_STRUCTS or kind in pointers.BOARD_STRUCTS:
            raise SystemExit(f"STATE_RESULT_LOCALS: {kind} is no structure of the state")
        if (function, kind) not in RESULTS_USED:
            raise SystemExit(f"STATE_RESULT_LOCALS: no variable of {function}'s is set only from a call that returns "
                             f"a pointer to {kind}")
