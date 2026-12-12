# license:BSD-3-Clause
# copyright-holders:Sebastian Toyos
"""
Name:        events.py
Description: the runs of code that write the sound chips, as one call of the sound layer's with musical values
Version:     0.1.0
Created:     12-12-2026
Modified:    12-12-2026
Author:      Sebastian Toyos

The sound program writes its chips a register at a time, between the state it keeps. The lines of sound_symbols.txt
here say which runs of it are one event of the layer the game's runtime has (its back-end writes the registers, at the
cycles the program did):

    event START-END NAME ARGUMENT=REGISTER@ADDRESS ...
        the code from START up to END (not in it): its chip writes go (the calls of the functions 'event_writer' lines
        name, the stores and reads of the board's devices, its ports' writes, the waits on them), and its time (every block that starts in
        it: the layer's function spends it, so that each write and each interrupt falls where it did); what it keeps
        in its own state stays, before the call. The call goes where the run ends. An argument is what a register holds
        after the instruction at an address of the run's blocks, two of them as the bytes of one value (a:l, the high one
        first), the byte a pointer or an address reaches then ([iy+1], [E01E]), or a constant (screen=1)
    event_whole START-END NAME ARGUMENT=REGISTER ...
        the same for code that does nothing but play: all of it goes, its loops and its ways too, and the call is in its
        place. The arguments are what their places hold where it starts; it can't store in the program's state
    event_quiet START-END
    event_timed START-END
        a chip's voice selected, which the event after it does itself: the stores and the waits go, the time stays
    event_value ADDRESS REGISTER VALUE
        the constant an instruction loads is another: the screen, where the register held the chip's value for it
    event_set ADDRESS REGISTER VALUE
        what a register the code has no use for there takes before an instruction, a constant or another register: the
        screen, for the event of a function both screens call; the voice an event_quiet's code selected
    event_writer NAME ...
        the functions that write a chip's register
    event_helper NAME ...
        the functions a run calls for a value only its chip writes take: the layer works it out, at the time it took

A run has one way through it once its waits are gone; anything else stops the decompile, and so does a register the
chip's functions change that the code after the run reads, or that the run stores in the program's state: the layer's
functions leave none. (What the function hands
back to its callers is not looked at: the scenarios are what says it.)
"""
import re
from dataclasses import dataclass, field
from pathlib import Path

from v60 import ir

from . import lift

NAME = "sound_event"    # the Effect: (its name, as an ir.Const of EVENTS' index; then the arguments)
SPAN = re.compile(r"([0-9A-F]{4})-([0-9A-F]{4})$")


@dataclass
class Event:
    start: int
    end: int
    name: str
    arguments: list = field(default_factory=list)    # [(name, register or None, address or value)]
    where: str = ""
    whole: bool = False


@dataclass
class Lines:
    events: list = field(default_factory=list)
    quiet: list = field(default_factory=list)     # [(start, end, where)]
    timed: list = field(default_factory=list)     # ... what only the original's time needs (events.untimed)
    values: dict = field(default_factory=dict)    # {address: (register, value, where)}
    sets: list = field(default_factory=list)      # [(address, register, value, where)]
    writers: set = field(default_factory=set)
    helpers: set = field(default_factory=set)


EVENTS = []    # the events applied, which the Effects number (z80/emit.py writes their names)


def span(text, where):
    match = SPAN.match(text)
    if not match or int(match[1], 16) >= int(match[2], 16):
        raise SystemExit(f"{where}: expected a run of code as START-END, not '{text}'")
    return int(match[1], 16), int(match[2], 16)


def register(text, where):
    if text.lower() != "a" and text.lower() not in lift.BYTES and text.lower() not in lift.PAIRS:
        raise SystemExit(f"{where}: no register {text}")
    return text.lower()


def held_value(text, where):
    """What an event line's argument says before its @: the IR of it."""
    pointer = re.match(r"\[(ix|iy|hl)(?:\+([0-9A-F]+))?\]$", text)
    if pointer:
        base = lift.reg(lift.PAIRS[pointer[1]])
        return ir.Load(ir.op("add", (base, lift.c16(int(pointer[2], 16))), 16) if pointer[2] else base, 8)
    place = re.match(r"\[([0-9A-F]{4})\]$", text)
    if place:
        return ir.Load(ir.const(int(place[1], 16), 16), 8)
    if ":" in text:
        high, low = (read_register(register(part, where)) for part in text.split(":", 1))
        if high.bits != 8 or low.bits != 8:
            raise SystemExit(f"{where}: '{text}' is no pair of bytes")
        return ir.op("or", (ir.op("shl", (ir.zext(high, 16), lift.c16(8)), 16), ir.zext(low, 16)), 16)
    return read_register(register(text, where))


def load(path):
    """The event lines of a symbols file."""
    lines = Lines()
    for number, text in enumerate(Path(path).read_text(encoding="utf-8").splitlines(), 1):
        parts = text.split("#", 1)[0].split()
        where = f"{Path(path).name}:{number}"
        if not parts or not parts[0].startswith("event"):
            continue
        if parts[0] in ("event", "event_whole") and len(parts) >= 3:
            event = Event(*span(parts[1], where), parts[2], where=where, whole=parts[0] == "event_whole")
            for argument in parts[3:]:
                name, equals, value = argument.partition("=")
                held, at, address = value.partition("@")
                at = at or (event.whole and not held[:1].isdigit())
                if not equals or not name.isidentifier() or bool(address) and event.whole:
                    raise SystemExit(f"{where}: expected ARGUMENT=REGISTER@ADDRESS or ARGUMENT=VALUE, not '{argument}'")
                event.arguments.append((name, held_value(held, where), int(address or "0", 16)) if at
                                       else (name, None, int(value, 0)))
            lines.events.append(event)
        elif parts[0] == "event_quiet" and len(parts) == 2:
            lines.quiet.append((*span(parts[1], where), where))
        elif parts[0] == "event_timed" and len(parts) == 2:
            lines.timed.append((*span(parts[1], where), where))
        elif parts[0] == "event_value" and len(parts) == 4:
            lines.values[int(parts[1], 16)] = (register(parts[2], where), int(parts[3], 0), where)
        elif parts[0] == "event_set" and len(parts) == 4:
            value = lift.c8(int(parts[3], 0)) if parts[3][0].isdigit() else read_register(register(parts[3], where))
            lines.sets.append((int(parts[1], 16), register(parts[2], where), value, where))
        elif parts[0] == "event_writer" and len(parts) > 1:
            lines.writers |= set(parts[1:])
        elif parts[0] == "event_helper" and len(parts) > 1:
            lines.helpers |= set(parts[1:])
        else:
            raise SystemExit(f"{where}: expected 'event START-END NAME ARGUMENT=...', "
                             "'event_whole START-END NAME ARGUMENT=...', 'event_quiet START-END', "
                             "'event_timed START-END', 'event_value ADDRESS REGISTER VALUE', 'event_set ADDRESS REGISTER VALUE', "
                             "'event_writer NAME ...' or 'event_helper NAME ...'")
    runs = sorted([(event.start, event.end, event.where) for event in lines.events] + lines.quiet)
    for (_, end, where), (start, _, other) in zip(runs, runs[1:]):
        if start < end:
            raise SystemExit(f"{other}: its code is in the run of {where} too")
    return lines


def origin(statement):
    return getattr(statement, "origin", None)


def device_place(node, device):
    return isinstance(node, ir.Const) and device(node.value & 0xFFFF)


def reads_device(statement, device):
    return any(isinstance(node, ir.Load) and device_place(node.address, device)
               for expression in ir.statement_expressions(statement) for node in ir.walk(expression))


def read_register(name):
    if name in lift.PAIRS:
        return lift.reg(lift.PAIRS[name])
    return lift.Lifter(None).read8(name)


def with_places(blocks, start, end):
    """The loads of the run through a pair a load before them in it gave a constant (ld hl,$C000; ld a,(hl)), at it."""
    known = {}
    for block in blocks:
        for statement in block.statements:
            if origin(statement) is None or not start <= origin(statement) < end:
                continue

            def change(node):
                return ir.Load(known[node.address.index], node.bits) if isinstance(node, ir.Load) \
                    and isinstance(node.address, ir.Reg) and node.address.index in known else None
            ir.map_statement(statement, change)
            if isinstance(statement, ir.SetReg):
                known.pop(statement.index, None)
                if isinstance(statement.value, ir.Const):
                    known[statement.index] = statement.value
            elif isinstance(statement, ir.Call):
                known.clear()


def without_device(statement, device):
    """The statement with what it reads from the chips as 0 (the MultiPCM is never busy): nothing the run keeps is."""
    def change(node):
        return ir.const(0, node.bits) if isinstance(node, ir.Load) and device_place(node.address, device) else None
    ir.map_statement(statement, change)


def targets(end):
    if isinstance(end, ir.Goto):
        return {end.target}
    if isinstance(end, ir.Branch):
        return {end.target, end.otherwise}
    return set(end.cases.values()) if isinstance(end, ir.Switch) else set()


def registers_read(statement):
    return {node.index for expression in ir.statement_expressions(statement) for node in ir.walk(expression)
            if isinstance(node, ir.Reg)}


def check_left(function, last, changed, event):
    """Stops where the code after the run reads a register the chip's functions change."""
    ways, seen = [(target, frozenset(changed)) for target in targets(last.end)], set()
    while ways:
        label, left = ways.pop()
        if (label, left) in seen:
            continue
        seen.add((label, left))
        block = function.blocks[label]
        for statement in [*block.statements, block.end]:
            read = registers_read(statement) & left
            if isinstance(statement, ir.SetReg) and statement.index in read:
                read -= {statement.index}    # (a byte of a pair set, the other as it is: it holds it still)
                kept = {statement.index}
            else:
                kept = set()
            if read:
                raise SystemExit(f"{event.where}: {', '.join(lift.NAMES[index] for index in sorted(read))} read at "
                                 f"{origin(statement):04X}, which the run's chip writes change")
            if isinstance(statement, ir.SetReg):
                left = left - {statement.index} | kept
        ways += [(target, left) for target in targets(block.end)]


def is_time(statement):
    return isinstance(statement, ir.Effect) and statement.name in ("z80_block", "z80_cycles")


def without_wait(block, inside, device):
    """The end of a block that only waits for the device (do ... while (its busy bit)): on to what follows."""
    end = block.end
    if not isinstance(end, ir.Branch) or not any(reads_device(statement, device) for statement in block.statements):
        return end
    if end.target == block.label:
        onward = end.otherwise
    elif end.otherwise == block.label:
        onward = end.target
    else:
        raise SystemExit(f"{block.label:04X}: a branch on a device that is no wait, in {inside}")
    gone = ir.Goto(onward)
    gone.origin = origin(end)
    return gone


def is_writer(statement, writers):
    return isinstance(statement, (ir.Call, ir.TailCall)) and statement.target in writers


def set_value(built, address, name, value, where):
    """The constant the instruction at 'address' loads into a register, another one."""
    found = 0
    wanted = lift.Lifter(None)
    wanted.write8(name, lift.c8(value))
    for function in built.values():
        for block in function.blocks.values():
            for at, statement in enumerate(block.statements):
                if origin(statement) == address and not is_time(statement):
                    if not isinstance(statement, ir.SetReg) or statement.index != wanted.statements[0].index:
                        raise SystemExit(f"{where}: the instruction at {address:04X} does not load {name}")
                    block.statements[at] = wanted.statements[0]
                    block.statements[at].origin = address
                    found += 1
    if not found:
        raise SystemExit(f"{where}: no instruction at {address:04X}")


def set_free(built, address, name, value, where):
    """A constant or another register's value in a register before the instruction at 'address'."""
    blocks = [block for function in built.values() for block in function.blocks.values() if address in block.addresses]
    if len(blocks) != 1:
        raise SystemExit(f"{where}: {address:04X} is in {len(blocks)} blocks")
    statements = blocks[0].statements
    at = next((at for at, statement in enumerate(statements) if origin(statement) == address and not is_time(statement)),
              len(statements))    # (a jump has no statement: the block's end)
    wanted = lift.Lifter(None)
    wanted.write8(name, value)
    for statement in wanted.statements:
        statement.origin = address
    statements[at:at] = wanted.statements


def quieten(built, start, end, where, device):
    """The chip's voice selected with its wait, gone; the time stays."""
    removed = 0
    for function in built.values():
        blocks = sorted((block for block in function.blocks.values()
                         if any(start <= address < end for address in block.addresses)), key=lambda one: one.addresses[0])
        with_places(blocks, start, end)
        for block in blocks:
            if start <= block.addresses[-1] < end:
                block.end = without_wait(block, where, device)
            kept = []
            for statement in block.statements:
                inside = origin(statement) is not None and start <= origin(statement) < end and not is_time(statement)
                if inside and isinstance(statement, ir.Store) and device_place(statement.address, device):
                    removed += 1
                    continue
                if inside:
                    without_device(statement, device)
                kept.append(statement)
            block.statements = kept
    if not removed:
        raise SystemExit(f"{where}: no chip access from {start:04X} to {end:04X}")


def outline(built, event, writers, helpers, device, writes):
    """One event's run in the function that holds it: the call in its place."""
    holders = [function for function in built.values() if event.start in
               {address for block in function.blocks.values() for address in block.addresses}]
    if len(holders) != 1:
        raise SystemExit(f"{event.where}: {event.start:04X} is in {len(holders)} functions")
    function = holders[0]
    blocks = sorted((block for block in function.blocks.values()
                     if any(event.start <= address < event.end for address in block.addresses)),
                    key=lambda block: block.addresses[0])
    labels = [block.label for block in blocks]
    temps = [ir.Temp(f"event{event.start:04X}_{name}", held.bits) if held else None
             for name, held, _ in event.arguments]
    taken, written, left = set(), 0, set()
    with_places(blocks, event.start, event.end)
    for position, block in enumerate(blocks):
        block.end = without_wait(block, event.where, device)
        if is_writer(block.end, writers):
            written += 1
            returned = ir.Return()
            returned.origin = origin(block.end)
            block.end = returned
        kept = []
        for at, statement in enumerate(block.statements):
            inside = origin(statement) is not None and event.start <= origin(statement) < event.end
            following = block.statements[at + 1] if at + 1 < len(block.statements) else None
            # (the refresh register, a random number, counts the run's time: what reads it in the run is the layer's)
            random = isinstance(statement, ir.Effect) and statement.name == "refresh_read"
            if random and inside and any(held and address == origin(statement) for _, held, address in event.arguments):
                raise SystemExit(f"{event.where}: an argument is the refresh register, read in the run's time")
            port = inside and isinstance(statement, ir.Effect) and statement.name == "port_out"
            written += port
            called = inside and is_writer(statement, writers | helpers)
            gone = inside and (is_time(statement) or random or called or port
                               or isinstance(statement, ir.Store) and device_place(statement.address, device))
            if called:
                # (what it leaves in the registers is the layer's, and so is what the run works out of it)
                written += is_writer(statement, writers)
                left |= {("r", index) for index in writes[statement.target]}
            elif inside and not gone:
                kind = {ir.SetReg: "r", ir.SetFlag: "f", ir.SetTemp: "t"}.get(type(statement))
                place = kind and (kind, statement.index if kind == "r" else statement.name if kind == "f"
                                  else statement.temp.name)
                of_layer = any((isinstance(node, ir.Reg) and ("r", node.index) or isinstance(node, ir.Flag)
                                and ("f", node.name) or isinstance(node, ir.Temp) and ("t", node.name)) in left
                               for expression in ir.statement_expressions(statement) for node in ir.walk(expression))
                if of_layer and place is None:
                    raise SystemExit(f"{event.where}: the run's code at {origin(statement):04X} keeps what its chip "
                                     "writes leave")
                if of_layer:
                    left.add(place)
                    gone = True
                elif place is not None:
                    left.discard(place)
            if isinstance(statement, ir.Call) and inside and not gone:
                raise SystemExit(f"{event.where}: the run calls {statement.target:04X}, which writes no chip")
            if not gone:
                if inside:
                    without_device(statement, device)
                kept.append(statement)
            if following is not None and origin(following) == origin(statement) and not is_time(statement):
                continue
            for index, (_, held, address) in enumerate(event.arguments):
                if held and index not in taken and address == origin(statement) and not is_time(statement):
                    if any(isinstance(node, ir.Reg) and ("r", node.index) in left for node in ir.walk(held)):
                        raise SystemExit(f"{event.where}: {event.arguments[index][0]} is what its chip writes leave")
                    kept.append(ir.SetTemp(temps[index], held))
                    kept[-1].origin = address
                    taken.add(index)
        block.statements = kept
        if position + 1 < len(blocks) and not (isinstance(block.end, ir.Goto) and block.end.target == labels[position + 1]):
            raise SystemExit(f"{event.where}: the run does not go on from block {block.label:04X} to the next")
    last = blocks[-1]
    if last.addresses[-1] >= event.end and last.addresses[0] >= event.start:
        raise SystemExit(f"{event.where}: the run ends inside block {last.label:04X}, whose time it can't part")
    outside = {target for block in function.blocks.values() if block not in blocks for target in targets(block.end)}
    if outside & set(labels[1:]):
        raise SystemExit(f"{event.where}: the run is entered in its middle")
    missing = [name for index, (name, held, _) in enumerate(event.arguments) if held and index not in taken]
    if missing:
        raise SystemExit(f"{event.where}: no instruction of the run where {', '.join(missing)} is taken")
    if not written:
        raise SystemExit(f"{event.where}: the run writes no chip")
    call = call_of(event, [temp if temp is not None else ir.const(value, 8)
                           for temp, (_, _, value) in zip(temps, event.arguments)])
    call.origin = max(address for address in last.addresses if address < event.end)
    # (one block: a temporary is its block's)
    first = blocks[0]
    for block in blocks[1:]:
        first.statements += block.statements
        first.addresses += block.addresses
        del function.blocks[block.label]
    first.end = last.end
    at = next((at for at, statement in enumerate(first.statements) if origin(statement) is not None
               and origin(statement) >= event.end), len(first.statements))
    first.statements.insert(at, call)
    check_left(function, first, {index for kind, index in left if kind == "r"}, event)


def call_of(event, arguments):
    EVENTS.append(event)
    return ir.Effect(NAME, (ir.const(len(EVENTS) - 1, 32), *arguments))


def replace_whole(built, event, writers, writes):
    """A run that only plays, with whatever ways through it, as its call."""
    holders = [(function, block) for function in built.values() for block in function.blocks.values()
               if event.start in block.addresses]
    if len(holders) != 1:
        raise SystemExit(f"{event.where}: {event.start:04X} is in {len(holders)} functions")
    function, first = holders[0]
    labels, ways, left, changed, written = set(), list(targets(first.end)), False, set(), 0
    from_start = [statement for statement in first.statements if origin(statement) is not None
                  and event.start <= origin(statement) < event.end and (statement is not first.statements[0] or first.label == event.start)]
    played = [*from_start, first.end]
    while ways:
        label = ways.pop()
        if label in labels:
            continue
        if label == event.end:
            left = True
            continue
        block = function.blocks[label]
        if any(not event.start <= address < event.end for address in block.addresses):
            raise SystemExit(f"{event.where}: the run goes on at {block.addresses[0]:04X}, out of it")
        labels.add(label)
        played += [*block.statements, block.end]
        ways += targets(block.end)
    for statement in played:
        if isinstance(statement, (ir.Call, ir.TailCall)):
            written += statement.target in writers
            changed |= writes[statement.target] if statement.target in writes else {lift.A, lift.HL, lift.BC, lift.DE}
        elif isinstance(statement, ir.SetReg):
            changed.add(statement.index)
        elif isinstance(statement, ir.Store) and not any(isinstance(node, ir.Reg) and node.index == lift.SP
                                                         for node in ir.walk(statement.address)):
            raise SystemExit(f"{event.where}: the run stores in the program's state at {origin(statement):04X}")
    if not written:
        raise SystemExit(f"{event.where}: the run writes no chip")
    for block in function.blocks.values():
        if block is not first and block.label not in labels and targets(block.end) & labels:
            raise SystemExit(f"{event.where}: the run is entered in its middle")
    for label in labels:
        del function.blocks[label]
    first.statements = [statement for statement in first.statements if statement not in from_start]
    call = call_of(event, [held if held is not None else ir.const(value, 8) for _, held, value in event.arguments])
    call.origin = event.start
    first.statements.append(call)
    first.end = ir.Goto(event.end) if left else ir.Return()
    first.end.origin = event.start
    check_left(function, first, changed - {lift.SP}, event)


def called(built):
    return {statement.target for function in built.values() for block in function.blocks.values()
            for statement in [*block.statements, block.end]
            if isinstance(statement, (ir.Call, ir.TailCall)) and statement.target is not None}


def drop_played(built, before):
    """The functions only the runs called, the layer's now, out of the program ('before': what it called with them)."""
    dropped = set()
    while gone := [entry for entry in built if entry in before and entry not in called(built)]:
        for entry in gone:
            del built[entry]
        dropped |= set(gone)
    return dropped


def check_played(built, device, ports, where):
    """Stops at a chip's place or port the program still reaches itself: 'ports' are those that are no chip's."""
    for entry, function in sorted(built.items()):
        for block in function.blocks.values():
            for statement in [*block.statements, block.end]:
                reached = isinstance(statement, ir.Effect) and statement.name == "port_out" and \
                    statement.args[0].value not in ports or isinstance(statement, ir.Store) and \
                    device_place(statement.address, device) or \
                    any(isinstance(node, ir.Load) and device_place(node.address, device)
                        for expression in ir.statement_expressions(statement) for node in ir.walk(expression))
                if reached:
                    raise SystemExit(f"{where}: the code at {origin(statement):04X} reaches a chip in no event's run")


def apply(built, program, path, device, writes_of, ports=()):
    """The event lines of 'path' over the functions just lifted, before their data flow; device(address) is true for
    the places of the board's chips, and writes_of(entries) says which registers each of the functions that write them
    leaves changed; 'ports' are the ports the program keeps. Returns the entries of the functions only the events
    called, which it takes out of 'built'."""
    EVENTS.clear()
    lines = load(path)
    entries = {name: entry for entry, name in program.names.items()}
    unknown = sorted((lines.writers | lines.helpers) - set(entries))
    if unknown:
        raise SystemExit(f"{Path(path).name}: event_writer or event_helper names no function: {', '.join(unknown)}")
    writers, helpers = ({entries[name] for name in names} for names in (lines.writers, lines.helpers))
    for address, (name, value, where) in sorted(lines.values.items()):
        set_value(built, address, name, value, where)
    for address, name, value, where in lines.sets:
        set_free(built, address, name, value, where)
    for start, end, where in lines.quiet:
        quieten(built, start, end, where, device)
    before = called(built)
    writes = writes_of(writers | helpers) if lines.events else {}
    for event in lines.events:
        if event.whole:
            replace_whole(built, event, writers, writes)
        else:
            outline(built, event, writers, helpers, device, writes)
    dropped = drop_played(built, before)
    if lines.events:
        check_played(built, device, ports, Path(path).name)
    return dropped


TIME = ("z80_block", "z80_cycles", "interrupts_on", "interrupts_off")


def without_run(built, start, end, where):
    """The run from 'start' to 'end' out of its function: what goes into it goes on at 'end'."""
    function = next((function for function in built.values() if start in function.blocks and end in function.blocks),
                    None)
    if function is None:
        raise SystemExit(f"{where}: no function has blocks at {start:04X} and {end:04X}")
    gone = {label for label in function.blocks if start <= label < end}
    for label in gone:
        del function.blocks[label]
    for block in function.blocks.values():
        ways = set(targets(block.end))
        if ways & gone:
            if ways - gone - {end}:
                raise SystemExit(f"{where}: block {block.label:04X} goes on somewhere else too")
            onward = ir.Goto(end)
            onward.origin = origin(block.end)
            block.end = onward


def untimed(built, path, names, ports=()):
    """The program without its processor's time (game_profile.SOUND_PROGRAM_TIME): no cycles, no interrupts on and off
    (the tick runs between two passes of the main loop, never inside one), and no write of the 'ports' it keeps, the
    ROM's window, which its C reads nothing through (its pointers say their bank); without the runs of 'path''s
    event_timed lines, the events of 'names', and the functions nothing calls any more."""
    for start, end, where in load(path).timed:
        without_run(built, start, end, where)
    for function in built.values():
        for block in function.blocks.values():
            block.statements = [statement for statement in block.statements if not (
                isinstance(statement, ir.Effect) and (
                    statement.name in TIME or statement.name == "port_out" and statement.args[0].value in ports or
                    statement.name == NAME and EVENTS[statement.args[0].value].name in names))]


def argument_of(temp):
    """The argument a temporary of outline's keeps, or None for any other."""
    match = re.fullmatch(r"event[0-9A-F]{4}_(\w+)", temp.name)
    return match[1] if match else None


def text(args, written):
    """The C of an event's call: 'written' the C of each argument."""
    return f"{EVENTS[args[0].value].name}({', '.join(written)});"
