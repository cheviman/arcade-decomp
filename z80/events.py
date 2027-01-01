# license:BSD-3-Clause
# copyright-holders:Sebastian Toyos
"""
Name:        events.py
Description: the runs of code that write the sound chips, as one call of the sound layer's with musical values
Version:     0.2.0
Created:     12-12-2026
Modified:    01-01-2027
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
        first), the byte a pointer or an address reaches then ([iy+1], [E01E]), or a constant (screen=1); after a <,
        what it holds before that instruction (pan=c@<0FA5); as NAME(hl), the program's structure or data it points at,
        written with that macro of the C's (patch=FM_PATCH(hl)@0C76)
    event_first START-END NAME ARGUMENT=REGISTER@ADDRESS ...
        the same, with the call where the run starts, once its arguments are taken: for one whose chip writes go in between
        what the program keeps of the same values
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
    event_store ADDRESS ...
        the instructions that reach a chip through a pointer the program keeps (a voice's registers): the C has no
        constant that says so
    event_port ADDRESS NAME
        a device's place that is no chip's sound (a port to the other processor, the data's bank, the voices' status): what
        the C reads there is NAME(), what it writes NAME(value)
    event_window NAME
        where the program lets its interrupt in for a few instructions (EI ... DI): NAME() there, which runs the
        interrupt's code if it was raised
    event_param NAME REGISTER ARGUMENT
        what a parameter is called in the layer's C, where an event_set gave the register another use
    event_time NAME ...
        the functions that are only the processor's time (the timer started again): they go, and so do their calls

A run has one way through it once its waits are gone; anything else stops the decompile, and so does what the chip's
functions change in a register, bit by bit, where the code after the run keeps it or takes its way by it, or where the run
stores it in the program's state: the layer's functions leave none. (What the function hands
back to its callers is not looked at: the scenarios are what says it.)
"""
import copy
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
    before: set = field(default_factory=set)      # the arguments (their names) taken before their instruction
    views: dict = field(default_factory=dict)     # {argument name: the macro it is written with}
    where: str = ""
    whole: bool = False
    first: bool = False    # the call goes where the run starts


@dataclass
class Lines:
    events: list = field(default_factory=list)
    quiet: list = field(default_factory=list)     # [(start, end, where)]
    timed: list = field(default_factory=list)     # ... what only the original's time needs (events.untimed)
    values: dict = field(default_factory=dict)    # {address: (register, value, where)}
    sets: list = field(default_factory=list)      # [(address, register, value, where)]
    writers: set = field(default_factory=set)
    helpers: set = field(default_factory=set)
    stores: set = field(default_factory=set)      # the instructions that reach a chip through a pointer
    ports: dict = field(default_factory=dict)     # {a device's place that is no chip's sound: the C's function}
    params: dict = field(default_factory=dict)    # {(function, register): its parameter's name}
    window: str = ""                              # ... and the interrupt's window's
    time: set = field(default_factory=set)        # the functions that are only time


EVENTS = []    # the events applied, which the Effects number (z80/emit.py writes their names)
PORTS = {}     # {place: the function of an event_port line}, for z80/emit.py too
STORES = set()    # the instructions of the event_store lines
BY_BITS = False   # what a run's chip writes change, bit by bit (the profile's SOUND_EVENT_BITS: a pair whose one byte they
#                   change keeps the other); off, a value anything of it changes is the layer's whole
STEADY = False    # a pointer a run takes on a step at a time, as one step once its chip writes are gone (SOUND_EVENT_STEPS)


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
        if parts[0] in ("event", "event_first", "event_whole") and len(parts) >= 3:
            event = Event(*span(parts[1], where), parts[2], where=where, whole=parts[0] == "event_whole",
                          first=parts[0] == "event_first")
            for argument in parts[3:]:
                name, equals, value = argument.partition("=")
                held, at, address = value.partition("@")
                if address.startswith("<"):
                    event.before.add(name)
                    address = address[1:]
                view = re.match(r"([A-Za-z_]\w*)\((\w+)\)$", held)
                if view:
                    event.views[name], held = view[1], view[2]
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
        elif parts[0] == "event_store" and len(parts) > 1:
            lines.stores |= {int(part, 16) for part in parts[1:]}
        elif parts[0] == "event_port" and len(parts) == 3 and parts[2].isidentifier():
            lines.ports[int(parts[1], 16)] = parts[2]
        elif parts[0] == "event_window" and len(parts) == 2 and parts[1].isidentifier():
            lines.window = parts[1]
        elif parts[0] == "event_param" and len(parts) == 4 and parts[3].isidentifier():
            lines.params[parts[1], register(parts[2], where)] = parts[3]
        elif parts[0] == "event_time" and len(parts) > 1:
            lines.time |= set(parts[1:])
        else:
            raise SystemExit(f"{where}: expected 'event START-END NAME ARGUMENT=...', "
                             "'event_first ...', 'event_whole START-END NAME ARGUMENT=...', 'event_quiet START-END', "
                             "'event_timed START-END', 'event_value ADDRESS REGISTER VALUE', 'event_set ADDRESS REGISTER VALUE', "
                             "'event_writer NAME ...', 'event_helper NAME ...', 'event_store ADDRESS ...', "
                             "'event_port ADDRESS NAME', 'event_window NAME', 'event_param NAME REGISTER ARGUMENT' or "
                             "'event_time NAME ...'")
    runs = sorted([(event.start, event.end, event.where) for event in lines.events] + lines.quiet)
    for (_, end, where), (start, _, other) in zip(runs, runs[1:]):
        if start < end:
            raise SystemExit(f"{other}: its code is in the run of {where} too")
    return lines


def origin(statement):
    return getattr(statement, "origin", None)


def device_place(node, device):
    return isinstance(node, ir.Const) and device(node.value & 0xFFFF)


def is_store(statement, device):
    """A write of a chip: at its place, or by an instruction of the event_store lines (its pointer is the chip's)."""
    if isinstance(statement, ir.Store):
        return device_place(statement.address, device) or origin(statement) in STORES
    return isinstance(statement, ir.Effect) and statement.name == "move_block" and origin(statement) in STORES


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


def width(bits):
    return (1 << bits) - 1


def place_read(node):
    """(kind, name) of the register, the flag or the temporary a node reads, as place_set's; or None."""
    return ("r", node.index) if isinstance(node, ir.Reg) else ("f", node.name) if isinstance(node, ir.Flag) \
        else ("t", node.name) if isinstance(node, ir.Temp) else None


def changed_bits(node, left):
    """Which bits of an expression's value depend on what is in 'left', {(kind, name): the bits of it}: a pair whose one
    byte was changed still has the other (BY_BITS; without it, all of them, where anything in it is)."""
    if not BY_BITS:
        return width(getattr(node, "bits", 1)) if any(left.get(place_read(inner)) for inner in ir.walk(node)) else 0
    if isinstance(node, ir.Reg):
        return left.get(("r", node.index), 0)
    if isinstance(node, ir.Flag):
        return left.get(("f", node.name), 0)
    if isinstance(node, ir.Temp):
        return left.get(("t", node.name), 0)
    if isinstance(node, ir.Load):
        return width(node.bits) if changed_bits(node.address, left) else 0
    if not isinstance(node, ir.Op):
        return 0
    found = [changed_bits(arg, left) for arg in node.args]
    if not any(found):
        return 0
    constant = next((arg.value for arg in node.args if isinstance(arg, ir.Const)), None)
    if node.name == "and" and constant is not None:
        return (found[0] | found[1]) & constant
    if node.name in ("and", "or", "xor"):
        return found[0] | found[1]
    if node.name in ("zext", "trunc"):
        return found[0] & width(node.bits)
    if node.name in ("shl", "shr") and isinstance(node.args[1], ir.Const):
        count = node.args[1].value
        return (found[0] << count if node.name == "shl" else found[0] >> count) & width(node.bits)
    return width(node.bits)


def place_set(statement):
    """(kind, name) of what a statement sets, or None."""
    if isinstance(statement, ir.SetReg):
        return "r", statement.index
    if isinstance(statement, ir.SetFlag):
        return "f", statement.name
    return ("t", statement.temp.name) if isinstance(statement, ir.SetTemp) else None


def goes_on(left, place, bits):
    """'left' once 'place' is set to a value with those bits of it changed."""
    if bits:
        left[place] = bits
    else:
        left.pop(place, None)


def check_left(function, last, changed, event):
    """Stops where the code after the run keeps, or goes one way or another by, what the chip's functions changed
    ('changed': as changed_bits')."""
    ways, seen = [(target, frozenset(changed.items())) for target in targets(last.end)], set()
    while ways:
        label, state = ways.pop()
        if (label, state) in seen:
            continue
        seen.add((label, state))
        block, left = function.blocks[label], dict(state)
        for statement in [*block.statements, block.end]:
            place = place_set(statement)
            if place is not None:
                goes_on(left, place, changed_bits(statement.value, left))
            elif any(changed_bits(expression, left) for expression in ir.statement_expressions(statement)):
                raise SystemExit(f"{event.where}: the code at {origin(statement):04X} takes what the run's chip writes "
                                 "change")
        ways += [(target, frozenset(left.items())) for target in targets(block.end)]


def is_time(statement):
    return isinstance(statement, ir.Effect) and statement.name in ("z80_block", "z80_cycles", "z80_halt")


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
                if inside and is_store(statement, device):
                    removed += 1
                    continue
                if inside:
                    without_device(statement, device)
                kept.append(statement)
            block.statements = kept
            steady(block)
    if not removed:
        raise SystemExit(f"{where}: no chip access from {start:04X} to {end:04X}")


def outline(built, event, writers, helpers, device, writes, timed):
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
    taken, written, left = set(), 0, {}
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
            stored = inside and is_store(statement, device)
            written += stored
            gone = inside and (is_time(statement) or random or called or port or stored)
            for index, (name, held, address) in enumerate(event.arguments):
                if held and index not in taken and name in event.before and address == origin(statement) \
                        and not is_time(statement):
                    kept.append(ir.SetTemp(temps[index], held))
                    kept[-1].origin = address
                    taken.add(index)
            if called:
                # (what it leaves in the registers is the layer's, and so is what the run works out of it)
                written += is_writer(statement, writers)
                left.update({("r", index): bits for index, bits in writes[statement.target].items()})
            elif inside and not gone:
                place = place_set(statement)
                bits = [changed_bits(expression, left) for expression in ir.statement_expressions(statement)]
                if any(bits) and place is None:
                    raise SystemExit(f"{event.where}: the run's code at {origin(statement):04X} keeps what its chip "
                                     "writes leave")
                if place is not None:
                    goes_on(left, place, bits[0])
                    # (a value all of it the layer's goes; one with a byte of the program's own in it stays)
                    gone = bits[0] == width(statement.value.bits)
            if isinstance(statement, ir.Call) and inside and not gone:
                raise SystemExit(f"{event.where}: the run calls {statement.target:04X}, which writes no chip")
            if not gone:
                if inside:
                    without_device(statement, device)
                kept.append(statement)
            if following is not None and origin(following) == origin(statement) and not is_time(statement):
                continue
            for index, (name, held, address) in enumerate(event.arguments):
                if held and index not in taken and name not in event.before and address == origin(statement) \
                        and not is_time(statement):
                    if changed_bits(held, left):
                        raise SystemExit(f"{event.where}: {event.arguments[index][0]} is what its chip writes leave")
                    kept.append(ir.SetTemp(temps[index], held))
                    kept[-1].origin = address
                    taken.add(index)
        block.statements = kept
        if position + 1 < len(blocks) and not (isinstance(block.end, ir.Goto) and block.end.target == labels[position + 1]):
            raise SystemExit(f"{event.where}: the run does not go on from block {block.label:04X} to the next")
    last = blocks[-1]
    if timed and last.addresses[-1] >= event.end and last.addresses[0] >= event.start:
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
    if event.first:
        at = max((at for at, statement in enumerate(first.statements)
                  if isinstance(statement, ir.SetTemp) and statement.temp in temps), default=-1) + 1
        call.origin = event.start
    else:
        at = next((at for at, statement in enumerate(first.statements) if origin(statement) is not None
                   and origin(statement) >= event.end), len(first.statements))
    first.statements.insert(at, call)
    steady(first)
    check_left(function, first, {place: bits for place, bits in left.items() if place[0] == "r"
                                 or place[0] == "f" and BY_BITS}, event)


def steady(block):
    """A pointer the block takes on a step at a time (inc hl), now that the chip writes between its steps are gone: each
    read is at its distance from where the pointer was, and the steps are one, where something else needs it (STEADY)."""
    if not STEADY:
        return
    steps = {}
    for statement in block.statements:
        if step_of(statement) is not None:
            steps[statement.index] = steps.get(statement.index, 0) + 1
    ahead = {index: 0 for index, count in steps.items() if count > 1}
    if not ahead:
        return
    kept = []

    def catch_up(indexes, at):
        for index in sorted(indexes):
            if ahead.get(index):
                kept.append(ir.SetReg(index, ir.op("add", (ir.Reg(index, 16), ir.const(ahead[index], 16)), 16)))
                kept[-1].origin = at
                ahead[index] = 0

    def moved(node):
        if isinstance(node, ir.Reg) and ahead.get(node.index):
            return ir.op("add", (node, ir.const(ahead[node.index], node.bits)), node.bits)
        if isinstance(node, ir.Op) and node.name == "add" and isinstance(node.args[1], ir.Const) \
                and isinstance(node.args[0], ir.Op) and node.args[0].name == "add" \
                and isinstance(node.args[0].args[1], ir.Const):
            total = node.args[0].args[1].value + node.args[1].value & (1 << node.bits) - 1
            return ir.op("add", (node.args[0].args[0], ir.const(total, node.bits)), node.bits)
        return None
    for statement in block.statements:
        step = step_of(statement)
        if step is not None and statement.index in ahead:
            ahead[statement.index] = ahead[statement.index] + step & 0xFFFF
            continue
        if isinstance(statement, ir.Call) or isinstance(statement, ir.Effect) and statement.name != NAME \
                and not is_time(statement):
            catch_up(ahead, origin(statement))    # (what it takes is not in its expressions)
        ir.map_statement(statement, moved)
        if isinstance(statement, ir.SetReg):
            if statement.index in ahead:
                ahead[statement.index] = 0    # (what it was ahead by is in its new value, where that takes it)
        kept.append(statement)
    catch_up(ahead, origin(kept[-1]) if kept else None)
    block.statements = kept


def step_of(statement):
    """How far a statement takes a pointer on (inc hl, dec hl), or None where it is something else."""
    if isinstance(statement, ir.SetReg) and isinstance(statement.value, ir.Op) and statement.value.name in ("add", "sub") \
            and statement.value.args[0] == ir.Reg(statement.index, 16) and isinstance(statement.value.args[1], ir.Const):
        return statement.value.args[1].value if statement.value.name == "add" else -statement.value.args[1].value
    return None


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
    labels, ways, left, changed, written = set(), list(targets(first.end)), False, {}, 0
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
            changed.update({("r", index): bits for index, bits in writes[statement.target].items()}
                           if statement.target in writes else
                           {("r", index): 0xFFFF for index in (lift.A, lift.HL, lift.BC, lift.DE)})
        elif isinstance(statement, ir.SetReg):
            changed["r", statement.index] = 0xFFFF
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
    call = call_of(event, [copy.deepcopy(held) if held is not None else ir.const(value, 8)
                           for _, held, value in event.arguments])
    call.origin = event.start
    first.statements.append(call)
    first.end = ir.Goto(event.end) if left else ir.Return()
    first.end.origin = event.start
    changed.pop(("r", lift.SP), None)
    check_left(function, first, changed, event)


def called(built):
    return {statement.target for function in built.values() for block in function.blocks.values()
            for statement in [*block.statements, block.end]
            if isinstance(statement, (ir.Call, ir.TailCall)) and statement.target is not None}


def drop_played(built, before):
    """The functions only the runs called, the layer's now, out of the program ('before': what it called with them)."""
    dropped = set()
    while gone := (before - called(built)) & set(built):
        for entry in gone:
            del built[entry]
        dropped |= gone
    return dropped


def check_played(built, device, ports, where, kept=()):
    """Stops at a chip's place or port the program still reaches itself: 'ports' are those that are no chip's, 'kept'
    the functions the runtime has its own of."""
    def chip(address):
        return device(address) and address not in PORTS

    for entry, function in sorted(built.items()):
        if entry in kept:
            continue
        for block in function.blocks.values():
            for statement in [*block.statements, block.end]:
                reached = isinstance(statement, ir.Effect) and statement.name == "port_out" and \
                    statement.args[0].value not in ports or is_store(statement, chip) or reads_device(statement, chip)
                if reached:
                    raise SystemExit(f"{where}: the code at {origin(statement):04X} reaches a chip in no event's run")


def apply(built, program, path, device, writes_of, ports=(), timed=True, checked=True):
    """The event lines of 'path' over the functions just lifted, before their data flow; device(address) is true for
    the places of the board's chips, and writes_of(entries) says which bits of which registers each of the functions that
    write them leaves changed, {entry: {register: bits}}; 'ports' are the ports the program keeps, 'timed' says that the
    C keeps its processor's time, and 'checked' that no chip may be reached in no event's run from here on (a caller that
    takes more out first checks it itself: check_played). Returns the entries of the functions only the events called,
    which it takes out of 'built'."""
    EVENTS.clear()
    lines = load(path)
    PORTS.clear()
    PORTS.update(lines.ports)
    STORES.clear()
    STORES.update(lines.stores)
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
            outline(built, event, writers, helpers, device, writes, timed)
    dropped = drop_played(built, before)
    if lines.events and checked:
        check_played(built, device, ports, Path(path).name)
    return dropped


TIME = ("z80_block", "z80_cycles", "z80_halt", "interrupts_on", "interrupts_off")


def without_run(built, start, end, where):
    """The run from 'start' to 'end' out of its function: what goes into it goes on at 'end'."""
    function = next((function for function in built.values() if start in function.blocks and end in function.blocks),
                    None)
    if function is None:
        raise SystemExit(f"{where}: no function has blocks at {start:04X} and {end:04X}")
    gone = {label for label in function.blocks if isinstance(label, int) and start <= label < end}
    if function.entry in gone:    # (the way in stays, with nothing in it)
        gone.discard(function.entry)
        function.blocks[function.entry].statements = []
        function.blocks[function.entry].end = ir.Goto(end)
        function.blocks[function.entry].end.origin = start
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


def without_functions(built, program, names, where):
    """The functions of the event_time lines out of the program, with their calls."""
    entries = {name: entry for entry, name in program.names.items()}
    unknown = sorted(name for name in names if entries.get(name) not in built)
    if unknown:
        raise SystemExit(f"{where}: event_time names no function: {', '.join(unknown)}")
    gone = {entries[name] for name in names}
    for entry in gone:
        del built[entry]
    for function in built.values():
        for block in function.blocks.values():
            block.statements = [statement for statement in block.statements
                                if not (isinstance(statement, ir.Call) and statement.target in gone)]
            if isinstance(block.end, ir.TailCall) and block.end.target in gone:
                returned = ir.Return()
                returned.origin = origin(block.end)
                block.end = returned
    return gone


def open_windows(built, name):
    """The interrupt's windows as calls of 'name' (event_window)."""
    for function in built.values():
        for block in function.blocks.values():
            for at, statement in enumerate(block.statements):
                if isinstance(statement, ir.Effect) and statement.name == "interrupts_on":
                    block.statements[at] = call_of(Event(origin(statement), origin(statement), name), [])
                    block.statements[at].origin = origin(statement)


def untimed(built, program, path, names, ports=()):
    """The program without its processor's time (game_profile.SOUND_PROGRAM_TIME): no cycles, no interrupts on and off
    (the tick runs between two passes of the main loop, never inside one), and no write of the 'ports' it keeps, the
    ROM's window, which its C reads nothing through (its pointers say their bank); without the runs of 'path''s
    event_timed lines, the events of 'names', and the functions nothing calls any more. Returns the entries of the
    functions that are gone: the event_time lines', and those only they and the runs called."""
    lines = load(path)
    before = called(built)
    for start, end, where in lines.timed:
        without_run(built, start, end, where)
    gone = without_functions(built, program, lines.time, Path(path).name)
    gone |= drop_played(built, before)
    if lines.window:
        open_windows(built, lines.window)
    for function in built.values():
        for block in function.blocks.values():
            block.statements = [statement for statement in block.statements if not (
                isinstance(statement, ir.Effect) and (
                    statement.name in TIME or statement.name == "port_out" and statement.args[0].value in ports or
                    statement.name == NAME and EVENTS[statement.args[0].value].name in names))]
    return gone


def argument_of(temp):
    """The argument a temporary of outline's keeps, or None for any other."""
    match = re.fullmatch(r"event[0-9A-F]{4}_(\w+)", temp.name)
    return match[1] if match else None


def text(args, written):
    """The C of an event's call: 'written' the C of each argument."""
    event = EVENTS[args[0].value]
    views = [event.views.get(name) for name, _, _ in event.arguments]
    return f"{event.name}({', '.join(f'{view}({one})' if view else one for view, one in zip(views, written))});"
