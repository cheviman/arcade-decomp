"""memory.LOOP_CLEARS: in the functions it names, a loop that clears memory block after block, each block right after
the one before (clear_video_ram: set_halfwords(block, block_halfwords, 0u) and block += 0x100u, 0x1FF times; boot:
clear_address[0] = fill and clear_address[1] = fill_high, eight words a time, 0x20 times), as one clear of what it
covers: memset of the C's places that cover those bytes exactly, whole and one after the other (the state's blocks,
STATE_BLOCKS: memset(game->isdn_races, 0, sizeof game->isdn_races); the block below one, pointers.BELOW, and that one:
memset(object_area_of(screen), ...) and memset(screen, ...); an area of the board's memories from its start to a
place it names: memset(video, 0, offsetof(struct video_ram, video_control))). Where those places hold what the C keeps
in the host's memory (a record with a host part, a variable of HOST_VARIABLES), the clears are bracketed by
HOST_ram_begin and HOST_ram_end, as the helper's string move was. The loop's variables and the assignments that set
them up go with it: each one is written again before it is read after the loop, or never read again. A loop of
repeats over a view of a whole record a pointer of the function's own points at, with the stores of its last block
after it (start_object: object_bytes = pointer_to(address_of(object)), 31 times two zero words and a step, and two
more), is memset(object, 0, sizeof *object) and the record's sync (object_sync: its host part from the bytes). A
function it names with no such loop, a loop over bytes that no whole places of the C cover, or a variable of the loop
read after it stops the decompile."""
import re

from . import memory, pointers

NUMBER = r"(0x[0-9A-F]+|\d+)u"
SETUP = re.compile(r"\t(\w+) = (.+);")
FILL_LOOP = [re.compile(r"\t\t(?:set|fill)_halfwords\((\w+), (\w+), 0u\);"),
             re.compile(r"\t\t(\w+) \+= (0x[0-9A-F]+|\d+)u?;")]
WORD_STORE = re.compile(r"\t\t(\w+)\[(\d+)\] = (\w+);")
STEP = re.compile(r"\t\t(\w+) \+= (\d+);")
COUNT_DOWN = re.compile(r"\t\t(\w+)--;")
LOOP_END = re.compile(r"\t\} while \((\w+) != 0u\);")
ELEMENT_BYTES = {"uint8_t": 1, "uint16_t": 2, "uint32_t": 4}


def stop(name, reason):
    raise SystemExit(f"LOOP_CLEARS: {name}: {reason}")


def number(text):
    found = re.fullmatch(NUMBER, text)
    return None if found is None else int(found.group(1), 0)


def setups(lines, do):
    """{variable: its C} of the assignments right before the line 'do', and the first of their lines."""
    first = do
    found = {}
    while first > 0:
        matched = SETUP.fullmatch(lines[first - 1])
        if matched is None or matched.group(1) in found:
            break
        found[matched.group(1)] = matched.group(2)
        first -= 1
    return found, first


def element_bytes(text, pointer):
    """The bytes of a value a pointer of the function's own points at (uint32_t *clear_address), or None."""
    found = re.search(rf"^\t(?:const )?(uint8_t|uint16_t|uint32_t) \*{pointer} = NULL;$", text, re.M)
    return None if found is None else ELEMENT_BYTES[found.group(1)]


def fills(lines, do, values, text):
    """(the walk's pointer, its bytes, the variables of the loop, the end line) for the loop at 'do' when its body
    clears one block right after the one before; None for any other loop."""
    if lines[do + 1] != "\t{":
        return None
    end = do + 2
    while end < len(lines) and not lines[end].startswith("\t}"):
        end += 1
    body = lines[do + 2:end]
    closing = LOOP_END.fullmatch(lines[end]) if end < len(lines) else None
    if closing is None or not body or COUNT_DOWN.fullmatch(body[-1]) is None \
            or COUNT_DOWN.fullmatch(body[-1]).group(1) != closing.group(1):
        return None
    counter = closing.group(1)
    count = number(values.get(counter, ""))
    if count is None or count == 0:
        return None
    body = body[:-1]
    if len(body) == 2 and FILL_LOOP[0].fullmatch(body[0]) and FILL_LOOP[1].fullmatch(body[1]):
        # (set_halfwords(block, halfwords, 0u); block += step;, or fill_halfwords and a step in elements where
        # block is a pointer of the function's own into a block of the board's)
        block, halfwords = FILL_LOOP[0].fullmatch(body[0]).groups()
        stepped, step = FILL_LOOP[1].fullmatch(body[1]).groups()
        size = number(values.get(halfwords, "")) if halfwords in values else number(halfwords)
        if stepped != block or block not in values or size is None \
                or int(step, 0) * (element_bytes(text, block) or 1) != size * 2:
            return None
        used = {block, counter} | ({halfwords} if halfwords in values else set())
        return block, count * size * 2, used, end
    # (POINTER[0] = fill; POINTER[1] = fill_high; POINTER += 2; ... again and again)
    pointer, group, stores = None, [], set()
    for line in body:
        stored, stepped = WORD_STORE.fullmatch(line), STEP.fullmatch(line)
        if stored is not None and (pointer is None or stored.group(1) == pointer) \
                and int(stored.group(2)) == len(group) and values.get(stored.group(3)) == "0u":
            pointer = stored.group(1)
            group.append(stored.group(3))
            stores.add(stored.group(3))
        elif stepped is not None and stepped.group(1) == pointer and int(stepped.group(2)) == len(group) and group:
            group = []
            stores.add(None)
        else:
            return None
    width = element_bytes(text, pointer) if pointer is not None else None
    steps = sum(1 for line in body if STEP.fullmatch(line))
    if group or width is None or pointer not in values or not steps:
        return None
    return pointer, count * (len(body) - steps) * width, {pointer, counter} | (stores - {None}), end


def dead_after(lines, end, names):
    """Whether each of 'names' is written again (VARIABLE = ..., at the function's own depth) before anything reads
    it after the line 'end', with no jump away before that, or never read again."""
    left = set(names)
    for line in lines[end + 1:]:
        if not left or line == "}":
            return True
        assigned = SETUP.fullmatch(line)
        mentioned = {name for name in left if re.search(rf"\b{name}\b", line)}
        if assigned is not None and assigned.group(1) in left \
                and not re.search(rf"\b{assigned.group(1)}\b", assigned.group(2)):
            left.discard(assigned.group(1))
            mentioned.discard(assigned.group(1))
        if mentioned:
            return False
        if re.search(r"\bgoto\b", line) or re.fullmatch(r"\w+:", line):
            return False
    return True


def host_part(emitter, struct, seen=frozenset()):
    """True when a record of 'struct' holds a field the C keeps in a host part, itself or in a structure inside it."""
    if struct == "object" or struct in emitter.record_structs:
        return True
    nested = emitter.layouts.nested.get(struct, {})
    return any(inner not in seen and host_part(emitter, inner, seen | {struct}) for _, inner, _ in nested.values())


def state_blocks(name, start, length):
    """[(member, its struct or None, its address)] of the state's blocks that cover 'length' bytes from 'start',
    whole and one after the other."""
    blocks = {address: (member, struct, (pointers.STRUCTS[struct] if struct else 1) * count)
              for address, member, struct, count in memory.STATE_BLOCKS}
    found, place = [], start
    while place < start + length:
        if place not in blocks:
            stop(name, f"a loop of clears of 0x{length:X} bytes from 0x{start:X}, which no whole places of the C's "
                       "cover")
        member, struct, size = blocks[place]
        found.append((member, struct, place))
        place += size
    if place != start + length:
        stop(name, f"a loop of clears of 0x{length:X} bytes from 0x{start:X}, which no whole places of the C's cover")
    return found


def hosted(emitter, struct, start, length):
    """Whether the bytes hold what the C keeps in the host's memory."""
    if struct is not None and host_part(emitter, struct):
        return True
    return any(item.host and start <= item.address < start + length for item in emitter.memory.variables.values())


def clears(name, start, length, emitter):
    """The C of the clear of 'length' bytes from the place the loop starts at (its C, 'start'), and whether it
    reaches the host's memory."""
    state = memory.STATE
    inner = re.fullmatch(r"pointer_to\((.+)\)", start)
    start = inner.group(1) if inner else start
    inner = re.fullmatch(r"address_of\((.+)\)", start)
    start = inner.group(1) if inner else start
    board = re.fullmatch(r"&(\w+)->(\w+)\[0\]", start)
    areas = {pointer: struct for pointer, struct, _ in memory.BOARD_AREAS.values()}
    if board is not None and board.group(1) in areas:
        # (a block of the board's, BOARD_BLOCKS, from its start: the whole block)
        pointer, wanted = board.groups()
        found = [(kind, count) for _, member, kind, count in memory.BOARD_BLOCKS if member == wanted]
        if len(found) != 1 or pointers.STRUCTS.get(found[0][0], 0) * found[0][1] != length:
            stop(name, f"a loop of clears of 0x{length:X} bytes from {start}, which no whole places of the C's cover")
        return [f"memset({pointer}->{wanted}, 0, sizeof {pointer}->{wanted});"], False
    address = number(start)
    member = re.fullmatch(rf"&{state}->(\w+)\[0\]|{state}->(\w+)", start)
    if member is not None:
        wanted = member.group(1) or member.group(2)
        address = next((block[0] for block in memory.STATE_BLOCKS if block[1] == wanted), None)
    below = re.fullmatch(r"(\w+)_of\((\w+)\)", start)
    if below is not None and memory.STATE_BELOW:
        above = next((above for above, (_, under) in pointers.BELOW.items() if under == below.group(1)), None)
        if above is None:
            stop(name, f"a loop of clears from {start}, a place the C names no block of")
        size, under = pointers.BELOW[above]
        if pointers.STRUCTS[under] != size or length not in (size, size + pointers.STRUCTS[above]):
            stop(name, f"a loop of clears of 0x{length:X} bytes from {start}, which no whole places of the C's cover")
        lines = [f"memset({start}, 0, sizeof(struct {under}));"]
        if length > size:
            lines.append(f"memset({below.group(2)}, 0, sizeof *{below.group(2)});")
        return lines, host_part(emitter, under) or (length > size and host_part(emitter, above))
    if address is None:
        stop(name, f"a loop of clears from {start}, a place the C names no block of")
    if memory.work_ram(address):
        found = state_blocks(name, address, length)
        lines = [f"memset({state}->{member}, 0, sizeof {state}->{member});" for member, _, _ in found]
        return lines, any(hosted(emitter, struct, place, (pointers.STRUCTS[struct] if struct else 1))
                          for _, struct, place in found)
    area = memory.hardware_area(address)
    if area not in memory.BOARD_AREAS or next(s for s, _, n in memory.HARDWARE if n == area) != address:
        stop(name, f"a loop of clears from 0x{address:X}, which is no start of an area of the board's the C keeps")
    pointer, struct, _ = memory.BOARD_AREAS[area]
    names = {item.address: item.name for item in emitter.memory.board.values() if item.area == pointer}
    names.update({block[0]: block[1] for block in memory.BOARD_BLOCKS})
    if address + length not in names:
        stop(name, f"a loop of clears of 0x{length:X} bytes from 0x{address:X}, which ends at no place of {pointer}'s")
    return [f"memset({pointer}, 0, offsetof(struct {struct}, {names[address + length]}));"], False


def undeclared(text, names):
    """The function's declarations without those of 'names' (none of them is used any more)."""
    lines = text.split("\n")
    for number_, line in enumerate(lines):
        if not re.fullmatch(r"\t(?:const )?\w+ \*?\w+ = (?:0|NULL)(?:, \*?\w+ = (?:0|NULL))*;", line):
            continue
        kind = line.split(" ")[0]
        parts = [part for part in line[len(kind) + 1:-1].split(", ")
                 if re.match(r"\*?(\w+)", part).group(1) not in names]
        lines[number_] = f"{kind} {', '.join(parts)};" if parts else None
    lines = [line for line in lines if line is not None]
    opening = lines.index("{")
    if lines[opening + 1] == "":    # (no declaration left: no blank line after them)
        del lines[opening + 1]
    return "\n".join(lines)


REPEAT = re.compile(r"\tfor \(uint32_t repeat = 0; repeat < (0x[0-9A-F]+|\d+)u; repeat\+\+\)")
ZERO_STORE = re.compile(r"\t*(\w+)\[(\d+)\] = 0u;")
RECORD_VIEW = re.compile(r"\t(\w+) = pointer_to\(address_of\((\w+)\)\);")


def record_fill(lines, at, text, emitter):
    """(the line of its view's set-up, the line of its last store, the record, its structure) for the loop at 'at' when
    it and the stores after it clear a whole record a pointer of the function's own points at (start_object's
    object_bytes = pointer_to(address_of(object)), then 31 times object_bytes[0] = 0u; object_bytes[1] = 0u;
    object_bytes += 2; and two stores more); None for any other loop."""
    repeat = REPEAT.fullmatch(lines[at])
    view = RECORD_VIEW.fullmatch(lines[at - 1]) if at > 0 else None
    if repeat is None or view is None or lines[at + 1] != "\t{":
        return None
    pointer, record = view.groups()
    kind = re.search(rf"^\t(?:const )?struct (\w+) \*{record} = NULL;$", text, re.M)
    width = element_bytes(text, pointer)
    if kind is None or width is None or kind.group(1) not in pointers.STRUCTS:
        return None
    end = at + 2
    while end < len(lines) and lines[end] != "\t}":
        end += 1
    body = lines[at + 2:end]
    stores = [ZERO_STORE.fullmatch(line) for line in body[:-1]]
    if not stores or any(store is None or store.group(1) != pointer or int(store.group(2)) != index
                         for index, store in enumerate(stores)) \
            or body[-1] != f"\t\t{pointer} += {len(stores)};":
        return None
    tail = [ZERO_STORE.fullmatch(line) for line in lines[end + 1:end + 1 + len(stores)]]
    if len(tail) != len(stores) or any(store is None or store.group(1) != pointer or int(store.group(2)) != index
                                       for index, store in enumerate(tail)):
        return None
    if (int(repeat.group(1), 0) + 1) * len(stores) * width != pointers.STRUCTS[kind.group(1)]:
        return None
    return at - 1, end + len(stores), record, kind.group(1)


def loop_clears(text, name, emitter):
    """The function's loops of clears as clears of what they cover (memory.LOOP_CLEARS)."""
    lines = text.split("\n")
    taken = []
    for at in [number_ for number_, line in enumerate(lines) if REPEAT.fullmatch(line)]:
        found = record_fill(lines, at, text, emitter)
        if found is None:
            continue
        first, end, record, struct = found
        pointer = RECORD_VIEW.fullmatch(lines[first]).group(1)
        if not dead_after(lines, end, {pointer}) or re.search(rf"&{pointer}\b", text):
            stop(name, f"a loop of clears whose variables ({pointer}) are read after it")
        written = [f"\tmemset({record}, 0, sizeof *{record});"]
        if struct == pointers.OBJECT or struct in emitter.record_structs:
            written.append(f"\t{struct}_sync({record});")    # (its host part's pointers, from the bytes)
        elif host_part(emitter, struct):
            written = [f"\t{memory.HOST}_ram_begin();"] + written + [f"\t{memory.HOST}_ram_end();"]
        taken.append((first, end, written, {pointer}))
    for do in [number_ for number_, line in enumerate(lines) if line == "\tdo"]:
        values, first = setups(lines, do)
        found = fills(lines, do, values, text)
        if found is None:
            continue
        pointer, length, used, end = found
        if not dead_after(lines, end, used) or re.search(r"&(?:" + "|".join(sorted(used)) + r")\b", text):
            stop(name, f"a loop of clears whose variables ({', '.join(sorted(used))}) are read after it")
        written, synced = clears(name, values[pointer], length, emitter)
        if synced:
            written = [f"{memory.HOST}_ram_begin();"] + written + [f"{memory.HOST}_ram_end();"]
        kept = [line for line in lines[first:do] if SETUP.fullmatch(line).group(1) not in used]
        taken.append((first, end, kept + ["\t" + line for line in written], used))
    if not taken:
        stop(name, "no loop of clears, one block right after the one before")
    gone = set()
    for first, end, written, used in sorted(taken, key=lambda item: item[0], reverse=True):
        lines[first:end + 1] = written
        gone |= used
    text = "\n".join(lines)
    return undeclared(text, {name_ for name_ in gone if not re.search(rf"\b{name_}\b", text.split("\n\n", 1)[-1])})
