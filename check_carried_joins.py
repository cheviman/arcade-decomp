"""Tries carried.py's JOINS_IN_PLACE (the profile's CARRIED_JOINS_IN_PLACE) on made-up IR: no ROM, no analysis, no
game (the machines and the made-up programs are those of CARRIED_PART_GLOBALS' check, from carried-put-back-try.py).

    python -B check_carried_joins.py PROFILE OUT [programs]          the checks (exit 1 if one fails)
    python -B check_carried_joins.py PROFILE OUT programs --dump     the IR of made-up programs with the option off, to
                                                                     OUT/dump.txt: the same text from two cores is the
                                                                     same IR (run it on this core and on ssriders')
    python -B check_carried_joins.py PROFILE OUT programs --dump --on   the same with the option on (it has to differ)

PROFILE is the game's tools/game_profile.py (only its settings are read), OUT a folder for what it writes; the core
is the one this file is in (CORE=DIR in the environment: another checkout). Each made-up program is run twice: as
lifted (one set of registers, pushes and pops as they are, the interrupt's handler with the registers put back after
it) and as the C has it once carry() and the clean up are through (each function its own variables, its parameters and
results from the signatures, the virtual registers global, put back around the handler as the runtime does). Both have
to write the same values to memory, with the option off and on, in every layout of CARRIED_PART_GLOBALS.
"""
import copy
import random
import sys
import types
from collections import Counter
from pathlib import Path

import os
args = [a for a in sys.argv[1:] if not a.startswith("--")]
core = Path(os.environ.get("CORE") or Path(__file__).resolve().parent)
profile_path, out = Path(args[0]), Path(args[1])
PROGRAMS = int(args[2]) if len(args) > 2 else 400
DUMP = "--dump" in sys.argv
DUMP_ON = "--on" in sys.argv
sys.dont_write_bytecode = True
sys.path.insert(0, str(core))
out.mkdir(parents=True, exist_ok=True)
(out / "symbols.txt").write_text("", encoding="ascii")
profile = types.ModuleType("game_profile")
real = {}
exec(profile_path.read_text(encoding="utf-8-sig").replace("import ssriders_rom as rom", "rom = None")
     .replace("Path(__file__).resolve().parent.parent", "Path('.')"), real)
for name, value in real.items():
    if name.isupper():
        setattr(profile, name, value)
profile.ROOT = out
profile.rom = types.SimpleNamespace(canonical_address=lambda a: a, PROGRAM_SIZE=0xC0000,
                                    PROGRAM_AREAS=((0, 0xC0000), (0, 0xC0000)))
profile.CARRIED_REGISTERS = True
sys.modules["game_profile"] = profile
from decompiler import carried, cleanup, dataflow, preserved, signatures  # noqa: E402
from m68000 import decompile  # noqa: E402
from decompiler.function import Block, Function  # noqa: E402
from v60 import ir  # noqa: E402

REGISTERS = (0, 1, 8, 9)
MASK = 0xFFFFFFFF
HANDLER = 0x100
PART_BITS = dict(dataflow.PARTS)


class Stop(Exception):
    pass


# ---- the two machines ----

class Machine:
    LIMIT = 4000

    def __init__(self, built, inputs):
        self.built, self.inputs = built, inputs
        self.read, self.steps, self.stores = 0, 0, []
        self.depth = 0          # (how many handlers are running: the second one is not interrupted)

    def value(self, node, frame):
        if isinstance(node, ir.Const):
            return node.value
        if isinstance(node, ir.Reg):
            return self.register(node.index, frame) & ir.MASKS[node.bits]
        if isinstance(node, ir.Temp):
            return frame["temps"][node.name]
        if isinstance(node, ir.Stack):
            return frame["slots"].get(node.offset, 0) & ir.MASKS[node.bits]
        if isinstance(node, ir.Load):
            self.read += 1
            return self.inputs[self.read % len(self.inputs)] & ir.MASKS[node.bits]
        args = [self.value(arg, frame) for arg in node.args]
        mask = ir.MASKS[node.bits]
        if node.name == "sext":
            bits = args[1]
            low = args[0] & ir.MASKS[bits]
            return (low | (mask & ~ir.MASKS[bits] if low >> bits - 1 & 1 else 0)) & mask
        return {"add": lambda: args[0] + args[1], "and": lambda: args[0] & args[1], "or": lambda: args[0] | args[1],
                "xor": lambda: args[0] ^ args[1], "trunc": lambda: args[0], "zext": lambda: args[0],
                "eq": lambda: int(args[0] == args[1])}[node.name]() & mask

    def run(self, entry, frame):
        function = self.built[entry]
        label = function.entry
        while True:
            block = function.blocks[label]
            for statement in block.statements:
                self.steps += 1
                if self.steps > self.LIMIT:
                    raise Stop
                if isinstance(statement, ir.SetTemp):
                    frame["temps"][statement.temp.name] = self.value(statement.value, frame)
                elif isinstance(statement, ir.SetReg):
                    self.set_register(statement.index, self.value(statement.value, frame), frame)
                elif isinstance(statement, ir.SetStack):
                    frame["slots"][statement.offset] = self.value(statement.value, frame)
                elif isinstance(statement, ir.Store):
                    self.stores.append((statement.address.value,
                                        self.value(statement.value, frame) & ir.MASKS[statement.bits]))
                elif isinstance(statement, ir.Call):
                    self.call(statement.target if statement.target is not None else
                              statement.choices[self.value(statement.address, frame) % len(statement.choices)], frame)
                elif isinstance(statement, ir.Effect):
                    if self.depth < 2:
                        self.depth += 1
                        self.interrupt(frame)
                        self.depth -= 1
                else:
                    raise TypeError(statement)
            end = block.end
            self.steps += 1
            if self.steps > self.LIMIT:
                raise Stop
            if isinstance(end, ir.Goto):
                label = end.target
            elif isinstance(end, ir.Branch):
                label = end.target if self.value(end.condition, frame) else end.otherwise
            elif isinstance(end, ir.TailCall):
                self.call(end.target, frame)
                return
            else:
                return


class Lifted(Machine):
    """As the processor: one set of registers"""

    def __init__(self, built, inputs):
        super().__init__(built, inputs)
        self.registers = Counter()

    def register(self, index, frame):
        return self.registers[index]

    def set_register(self, index, value, frame):
        self.registers[index] = value & MASK

    def call(self, target, frame):
        self.run(target, {"temps": {}, "slots": {}})

    def interrupt(self, frame):
        before = Counter(self.registers)
        self.call(HANDLER, frame)
        self.registers = before


class AsC(Machine):
    """As the C: the virtual registers global, the rest each function's own"""

    def __init__(self, built, inputs, found, flow):
        super().__init__(built, inputs)
        self.found, self.flow = found, flow
        self.globals = Counter()

    def register(self, index, frame):
        return self.globals[index] if index >= decompile.VIRTUAL_BASE else frame["registers"][index]

    def set_register(self, index, value, frame):
        (self.globals if index >= decompile.VIRTUAL_BASE else frame["registers"])[index] = value & MASK

    def call(self, target, frame):
        signature = self.found[target]
        results = {value[1] for value in signature.results if value[0] == "r"}
        taken = results | {value[1] for value in signature.params if value[0] == "r"}
        own = {"temps": {}, "slots": {}, "registers": Counter({index: frame["registers"][index] for index in taken})}
        self.run(target, own)
        writes = self.flow.summaries[target].writes
        for index in results:
            for part, bits in dataflow.PARTS:
                if ("r", index, part) in writes:
                    frame["registers"][index] = frame["registers"][index] & ~bits & MASK \
                        | own["registers"][index] & bits

    def interrupt(self, frame):
        before = Counter(self.globals)
        self.run(HANDLER, {"temps": {}, "slots": {}, "registers": Counter()})
        self.globals = before


def stores_of(machine, entry):
    frame = {"temps": {}, "slots": {}, "registers": Counter()}
    try:
        machine.run(entry, frame)
    except Stop:
        pass
    return machine.stores


# ---- through the core ----

def through(built, put_back, cuts, reads=False, parts=False, joins=False):
    """(carry()'s signatures and flow, the copies it wrote) of 'built', changed in place as write_c does up to the
    clean up; a string instead when it stops"""
    decompile.configure()
    if hasattr(decompile, "CARRIED_PART_GLOBALS"):
        decompile.CARRIED_PART_GLOBALS = parts
    decompile.CARRIED_PUT_BACK = put_back
    decompile.CARRIED_HANDLER_READS = reads
    profile.CARRIED_CUTS = cuts
    profile.CARRIED_JOINS_IN_PLACE = joins
    signatures.OPEN = set()
    handlers = [HANDLER] * 47
    names = {entry: f"f_{entry:04X}" for entry in built}
    program = types.SimpleNamespace(names=names, handlers=handlers, analysis=types.SimpleNamespace(
        pointer_writes=[], table_writes=[], pointer_tables={}, table_targets={}, symbols={}))
    flow = dataflow.Program(built, program.analysis, [HANDLER], signatures.CONTEXT)
    flow.solve()
    options = {"interrupted": True} if reads else {}
    while sum(len(preserved.analyse(function, flow.call_writes, context=signatures.CONTEXT, **options))
              for function in built.values()):
        flow.solve()
    if reads:
        # (as analyse() does, with the conditions it recovers or without)
        flow.handler_registers = frozenset(range(15))
        flow.reset()
        flow.solve()
    flow.conditions_recovered = 0
    found = signatures.compute(flow)
    count = {}
    original = carried.Analysis.put_back_copies

    def counted(self, used):
        written, refused = original(self, used)
        count["written"] = len(written)
        return written, refused
    carried.Analysis.put_back_copies = counted
    said, sys.stdout = sys.stdout, sys.stdout if getattr(through, "shown", False) else open(out / "said.txt", "w", encoding="utf-8")
    try:
        flow, found, carrying = decompile.carry(program, built, flow, found)
    except SystemExit as problem:
        return str(problem)
    finally:
        if sys.stdout is not said:
            sys.stdout.close()
        sys.stdout = said
        carried.Analysis.put_back_copies = original
    arguments = decompile.by_value(found)
    for entry, function in built.items():
        cleanup.eliminate(flow, function, found[entry].results, signatures.CONTEXT, arguments)
    kept = sum(isinstance(statement, ir.SetStack) and statement.offset <= -0x7D000000
               for function in built.values() for block in function.blocks.values() for statement in block.statements)
    through.results = sum(len(signature.results) for signature in found.values())
    through.params = sum(len(signature.params) for signature in found.values())
    return found, flow, count.get("written", 0), kept, carrying


# ---- made-up programs ----

class Maker:
    """A function at a time, from random pieces"""

    def __init__(self, choose, entry, callees, waits):
        self.choose, self.callees, self.waits = choose, callees, waits
        self.function = Function(entry, f"f_{entry:04X}")
        self.next = entry
        self.temp = 0
        self.depth = 0
        self.block = self.new_block()

    def new_block(self):
        block = Block(self.next)
        self.next += 1
        self.function.blocks[block.label] = block
        return block

    def add(self, statement):
        statement.origin = self.block.label
        self.block.statements.append(statement)

    def value(self, index):
        choose = self.choose
        kind = choose.randrange(4)
        constant = ir.Const(choose.getrandbits(32), 32)
        if kind == 0:
            return constant
        other = ir.Reg(choose.choice(REGISTERS))
        if kind == 1:
            return other
        return ir.op(choose.choice(("add", "xor")), (other if kind == 2 else ir.Reg(index), constant), 32)

    def write(self):
        index = self.choose.choice(REGISTERS)
        value = self.value(index)
        keep = self.choose.choice((0, 0, 0xFFFFFF00, 0xFFFF0000))
        if keep:
            bits = 8 if keep == 0xFFFFFF00 else 16
            value = ir.op("or", (ir.op("and", (ir.Reg(index), ir.Const(keep, 32)), 32),
                                 ir.op("zext", (ir.op("trunc", (value, bits), bits) if False else
                                                ir.Op("trunc", (value,), bits),), 32)), 32)
        self.add(ir.SetReg(index, value))

    def store(self):
        bits = self.choose.choice((8, 16, 32))
        value = ir.Reg(self.choose.choice(REGISTERS))
        self.add(ir.Store(ir.Const(0x104000 + self.choose.randrange(64), 32),
                          value if bits == 32 else ir.Op("trunc", (value,), bits), bits))

    def condition(self):
        self.temp += 1
        temp = ir.Temp(f"t{self.function.entry:X}_{self.temp}", 32)
        self.add(ir.SetTemp(temp, ir.Load(ir.Const(0x105000, 32), 32)))
        return ir.op("eq", (ir.op("and", (temp, ir.Const(1, 32)), 32), ir.Const(0, 32)), 1)

    def pieces(self, count, pushed):
        for _ in range(count):
            kind = self.choose.random()
            if kind < 0.25:
                self.write()
            elif kind < 0.40:
                self.store()
            elif kind < 0.58 and self.callees:
                if self.choose.random() < 0.3 and len(self.callees) > 1:
                    self.temp += 1
                    temp = ir.Temp(f"t{self.function.entry:X}_{self.temp}", 32)
                    self.add(ir.SetTemp(temp, ir.Load(ir.Const(0x105000, 32), 32)))
                    self.add(ir.Call(address=temp, choices=tuple(sorted(self.choose.sample(
                        self.callees, self.choose.randrange(2, min(4, len(self.callees)) + 1))))))
                else:
                    self.add(ir.Call(target=self.choose.choice(self.callees)))
            elif kind < 0.82 and pushed < 3:
                # a push and its pop around other pieces
                saved = self.choose.sample(REGISTERS, self.choose.choice((1, 1, 2)))
                for place, index in enumerate(saved):
                    self.add(ir.SetStack(-4 * (8 * pushed + place + 1), ir.Reg(index), 32))
                self.pieces(self.choose.randrange(1, 4), pushed + 1)
                for place, index in enumerate(saved):
                    self.add(ir.SetReg(index, ir.Stack(-4 * (8 * pushed + place + 1), 32)))
            elif kind < 0.90:
                condition = self.condition()
                before, inside = self.block, self.new_block()
                self.block = inside
                self.pieces(self.choose.randrange(1, 3), pushed)
                if not pushed and self.choose.random() < 0.3:
                    self.block.end = ir.TailCall(self.choose.choice(self.callees)) \
                        if self.callees and self.choose.random() < 0.5 else ir.Return()
                last, after = self.block, self.new_block()
                before.end = ir.Branch(condition, inside.label, after.label)
                if last.end is None:
                    last.end = ir.Goto(after.label)
                self.block = after
            elif kind < 0.97:
                before, inside = self.block, self.new_block()
                before.end = ir.Goto(inside.label)
                self.block = inside
                self.pieces(self.choose.randrange(1, 3), pushed)
                condition = self.condition()
                after = self.new_block()
                self.block.end = ir.Branch(condition, inside.label, after.label)
                self.block = after
            elif self.waits:
                self.add(ir.Effect("frame_wait"))

    def make(self, count):
        self.pieces(count, 0)
        self.block.end = ir.TailCall(self.choose.choice(self.callees)) \
            if self.callees and self.choose.random() < 0.2 else ir.Return()
        return self.function


def made_up(seed, waits=False):
    """'waits': with waits for a frame, whose interrupt's handler reads the registers (carried.py leaves out what
    only a handler reads, so those can differ without any copy)"""
    choose = random.Random(seed)
    entries = [0x1000 * number for number in range(1, choose.randrange(5, 9))]
    built = {}
    for number, entry in enumerate(entries):
        built[entry] = Maker(choose, entry, entries[number + 1:], waits).make(choose.randrange(2, 7))
    # the main loop: some of them one after another, over and over (what one leaves, a later one reads)
    main = Maker(choose, 0x200, [], False)
    for _ in range(choose.randrange(3, 7)):
        main.add(ir.Call(target=choose.choice(entries)))
    main.block.end = ir.Goto(0x201)
    looped = main.new_block()
    for _ in range(choose.randrange(3, 7)):
        main.add(ir.Call(target=choose.choice(entries)))
        looped.statements.append(ir.Call(target=choose.choice(entries)))
    looped.end = ir.Goto(0x201)
    built[0x200] = main.function
    if waits:
        handler = Maker(choose, HANDLER, entries[-2:], choose.random() < 0.5)
        if choose.random() < 0.6:
            # (a first part between a push of everything and its pop, as 001EF2)
            for place, index in enumerate(REGISTERS):
                handler.add(ir.SetStack(-0x200 - 4 * place, ir.Reg(index), 32))
            handler.pieces(2, 0 if False else 3)
            for place, index in enumerate(REGISTERS):
                handler.add(ir.SetReg(index, ir.Stack(-0x200 - 4 * place, 32)))
        built[HANDLER] = handler.make(4)
        if choose.random() < 0.5:
            main.waits_too = True
            looped.statements.append(ir.Effect("take_interrupts"))
    else:
        built[HANDLER] = Function(HANDLER, "handler")
        built[HANDLER].blocks[HANDLER] = Block(HANDLER, [], ir.Return())
    return built, [choose.getrandbits(32) for _ in range(97)]


# ---- by hand: one function below another ----

def by_hand(outer_saves=False, read_after=True, entry_loop=False, waits=False, tail=False):
    """0x2000 pushes A1 around 0x4000, two calls below, which sets it for 0x5000 to read in the next turn; 0x6000
    reads what it had before. 'outer_saves': through 0x1000, which puts back A1 as well"""
    def function(entry, blocks):
        made = Function(entry, f"f_{entry:04X}")
        for label, statements, end in blocks:
            for statement in statements:
                statement.origin = label
            made.blocks[label] = Block(label, statements, end)
        return made

    def store(place, index=9):
        return ir.Store(ir.Const(place, 32), ir.Reg(index), 32)
    push = [ir.SetStack(-4, ir.Reg(9), 32)]
    pop = [ir.SetReg(9, ir.Stack(-4, 32))]
    body = push + [ir.Call(target=0x3000)] + pop + ([ir.Effect("frame_wait")] if waits else [])
    if entry_loop:
        temp = ir.Temp("again", 32)
        keeps = function(0x2000, [(0x2000, body + [ir.SetTemp(temp, ir.Load(ir.Const(0x105000, 32), 32))],
                                  ir.Branch(ir.op("eq", (temp, ir.Const(1, 32)), 1), 0x2000, 0x2001)),
                                 (0x2001, [], ir.Return())])
    else:
        keeps = function(0x2000, [(0x2000, body, ir.TailCall(0x6000) if tail else ir.Return())])
    called = 0x1000 if outer_saves else 0x2000
    built = {
        0x200: function(0x200, [(0x200, [], ir.Goto(0x201)),
                                (0x201, [ir.Call(target=0x5000), ir.Call(target=0x7000), ir.Call(target=called)]
                                 + ([ir.Call(target=0x6000)] if read_after and not tail else [])
                                 + [ir.Call(target=0x4000 if read_after else 0x9000)], ir.Goto(0x201))]),
        0x9000: function(0x9000, [(0x9000, [ir.SetReg(9, ir.Const(0x123456, 32))], ir.Return())]),
        0x1000: function(0x1000, [(0x1000, [ir.SetStack(-4, ir.Reg(9), 32), ir.Call(target=0x2000),
                                            ir.Call(target=0x8000), ir.SetReg(9, ir.Stack(-4, 32))], ir.Return())]),
        0x2000: keeps,
        0x3000: function(0x3000, [(0x3000, [ir.Call(target=0x4000)], ir.Return())]),
        0x4000: function(0x4000, [(0x4000, [ir.SetReg(9, ir.op("add", (ir.Reg(9), ir.Const(0x10101, 32)), 32))],
                                   ir.Return())]),
        0x5000: function(0x5000, [(0x5000, [store(0x104000)], ir.Return())]),
        0x6000: function(0x6000, [(0x6000, [store(0x104004)], ir.Return())]),
        0x7000: function(0x7000, [(0x7000, [ir.SetReg(9, ir.op("xor", (ir.Reg(9), ir.Const(0x5500AA, 32)), 32))],
                                   ir.Return())]),
        0x8000: function(0x8000, [(0x8000, [store(0x104008, 8)], ir.Return())]),
        HANDLER: function(HANDLER, [(HANDLER, [store(0x10400C)], ir.Return())]),
    }
    return built, [3, 1, 4, 1, 5, 9, 2, 6]


def jobs(where="own", waits="main", nested=False, trap=False, bare=False):
    """Sunset Riders' main loop, as 001156: jobs through a table, then the wait (frame_wait, its instruction and
    take_interrupts). A job (05ABA4) uses D5 as the width of its loop and leaves it there: 'where' it is set: in the
    job's own loop ("own"), before it goes on in the function with the loop ("before", 05ABA4 to 05ABE8), in the
    function it goes on in ("after", 05ABA4 to 05ABBC), in one it calls ("called") or in one that comes after a
    function that pushes and pops it ("kept"). The handler (001EF2) pushes D5, runs code that changes it, pops it,
    and three calls down its low byte is read, and changed. 'waits': "main", or "down" (two calls below the main
    loop, which then pushes D5 around it). 'nested': an interrupt may come in the handler's second part. 'trap': the
    wait is in a function of its own that does nothing with the registers (a TRAP's handler). 'bare': the handler
    neither keeps its registers nor sets any: nobody but the code it interrupts has a value for the one read below"""
    def function(entry, blocks):
        made = Function(entry, f"f_{entry:04X}")
        for label, statements, end in blocks:
            for statement in statements:
                statement.origin = label
            made.blocks[label] = Block(label, statements, end)
        return made

    def load(name):
        return ir.SetTemp(ir.Temp(name, 32), ir.Load(ir.Const(0x105000, 32), 32))

    def loop(entry, width, end):
        """The loop of 'width' turns in D7, from D5's low word, as 05ABE8; then 'end'"""
        statements = [] if width is None else [ir.SetReg(5, ir.Const(width, 32))]
        count = ir.Temp(f"c{entry:X}", 32)
        return [(entry, statements + [ir.SetReg(7, ir.op("and", (ir.Reg(5), ir.Const(0x3, 32)), 32))],
                 ir.Goto(entry + 1)),
                (entry + 1, [ir.Store(ir.Const(0x104010, 32), ir.Reg(7), 32),
                             ir.SetTemp(count, ir.op("add", (ir.Reg(7), ir.Const(MASK, 32)), 32)),
                             ir.SetReg(7, count)],
                 ir.Branch(ir.op("eq", (count, ir.Const(MASK, 32)), 1), entry + 2, entry + 1)),
                (entry + 2, [], end)]
    waiting = [ir.Effect("frame_wait"), load("queue"), ir.SetReg(1, ir.Temp("queue", 32)), ir.Effect("take_interrupts")]
    if trap:
        waiting = waiting[:3] + [ir.Call(target=0xA000)]
    table = (0x1000, 0x2000, 0x3000)
    call = [load("job"), ir.Call(address=ir.Temp("job", 32), choices=table)]
    after = {"own": loop(0x2000, 0x27, ir.Return()),
             "before": [(0x2000, [ir.SetReg(5, ir.Const(0x27, 32))], ir.TailCall(0x4000))],
             "after": [(0x2000, [load("way")], ir.Branch(ir.op("eq", (ir.op("and", (
                 ir.Temp("way", 32), ir.Const(1, 32)), 32), ir.Const(0, 32)), 1), 0x2001, 0x2002)),
                       (0x2001, [ir.SetReg(5, ir.Const(0x27, 32))], ir.TailCall(0x4000)),
                       (0x2002, [], ir.TailCall(0x5000))],
             "called": [(0x2000, [ir.Call(target=0x5000), ir.Store(ir.Const(0x104014, 32), ir.Reg(6), 8 * 4)],
                         ir.Return())],
             "kept": [(0x2000, [ir.SetReg(5, ir.Const(0x27, 32)), ir.Call(target=0x6000)], ir.TailCall(0x4000))]}[where]
    main = [(0x201, waiting + call, ir.Goto(0x201))] if waits == "main" else \
        [(0x201, call + [ir.Call(target=0x7000)], ir.Goto(0x201))]
    built = {
        0x200: function(0x200, [(0x200, [], ir.Goto(0x201))] + main),
        # a job that uses nothing of D5, one that reads what it has for itself, and the one above
        0x1000: function(0x1000, [(0x1000, [ir.Store(ir.Const(0x104018, 32), ir.Reg(1), 32)], ir.Return())]),
        0x2000: function(0x2000, after),
        0x3000: function(0x3000, [(0x3000, [ir.SetReg(5, ir.Const(0x5C, 32)),
                                            ir.Store(ir.Const(0x10401C, 32), ir.Reg(5), 32)], ir.Return())]),
        0x4000: function(0x4000, loop(0x4000, None, ir.Return())),
        0x5000: function(0x5000, [(0x5000, [ir.SetReg(5, ir.Const(0x23, 32))], ir.TailCall(0x4000))]),
        # pushes D5, uses it for itself and pops it
        0x6000: function(0x6000, [(0x6000, [ir.SetStack(-4, ir.Reg(5), 32), ir.SetReg(5, ir.Const(0x66, 32)),
                                            ir.Store(ir.Const(0x104020, 32), ir.Reg(5), 32),
                                            ir.SetReg(5, ir.Stack(-4, 32))], ir.Return())]),
        # pushes D5, changes it, waits, pops it and waits again
        0x7000: function(0x7000, [(0x7000, [ir.SetStack(-4, ir.Reg(5), 32), ir.SetReg(5, ir.Const(0x77, 32)),
                                            ir.Call(target=0x8000), ir.Effect("take_interrupts"),
                                            ir.SetReg(5, ir.Stack(-4, 32)), ir.Effect("take_interrupts")],
                                   ir.Return())]),
        0x8000: function(0x8000, [(0x8000, [load("queue8"), ir.SetReg(1, ir.Temp("queue8", 32)),
                                            ir.Effect("frame_wait")], ir.Return())]),
        0xA000: function(0xA000, [(0xA000, [ir.Effect("take_interrupts")], ir.Return())]),
        HANDLER: function(HANDLER, [(HANDLER, [ir.Call(target=0xC000)], ir.Return())]) if bare else
                 function(HANDLER, [(HANDLER, [ir.SetStack(-4 * n - 4, ir.Reg(n), 32) for n in (1, 5, 6, 7)]
                                     + [ir.Call(target=0xB000)]
                                     + [ir.SetReg(n, ir.Stack(-4 * n - 4, 32)) for n in (1, 5, 6, 7)]
                                     + ([ir.Effect("take_interrupts")] if nested else [])
                                     + [ir.Call(target=0xC000)], ir.Return())]),
        0xB000: function(0xB000, [(0xB000, [ir.SetReg(5, ir.Const(0xBB, 32)),
                                            ir.Store(ir.Const(0x104024, 32), ir.Reg(5), 32)], ir.Return())]),
        0xC000: function(0xC000, [(0xC000, [ir.Call(target=0xD000)], ir.Return())]),
        0xD000: function(0xD000, [(0xD000, [ir.Call(target=0xE000)], ir.Return())]),
        0xE000: function(0xE000, [(0xE000, [ir.Store(ir.Const(0x104028, 32), ir.Op("trunc", (ir.Reg(5),), 8), 8),
                                            ir.SetReg(5, ir.op("xor", (ir.Reg(5), ir.Const(0x5A, 32)), 32)),
                                            ir.Store(ir.Const(0x10402C, 32), ir.Op("trunc", (ir.Reg(5),), 8), 8)],
                                   ir.Return())]),
    }
    return built, [3, 1, 4, 1, 5, 9, 2, 6, 5, 3, 5, 8, 9, 7]


def itself():
    """What the handler reads once everything is known: nothing. Its call of 0x6000 looks like one that reads r5
    while what 0x6000 hands back is worked out (r6, which 0x7000 makes r7 from, comes after r5, which 0x1000 reads),
    and as it may be interrupted after it, r5 would be live there for itself, whatever comes later"""
    def function(entry, blocks):
        made = Function(entry, f"f_{entry:04X}")
        for label, statements, end in blocks:
            made.blocks[label] = Block(label, statements, end)
        return made
    temp = ir.Temp("way", 32)
    return {
        0x200: function(0x200, [(0x200, [ir.Effect("frame_wait"), ir.Call(target=0x1000)], ir.Goto(0x200))]),
        0x1000: function(0x1000, [(0x1000, [ir.Call(target=0x6000),
                                            ir.Store(ir.Const(0x104000, 32), ir.Reg(5), 32)], ir.Return())]),
        0x6000: function(0x6000, [(0x6000, [ir.SetReg(6, ir.Const(6, 32)),
                                            ir.SetTemp(temp, ir.Load(ir.Const(0x105000, 32), 32))],
                                   ir.Branch(ir.op("eq", (temp, ir.Const(1, 32)), 1), 0x6001, 0x6002)),
                                  (0x6001, [ir.SetReg(5, ir.Const(5, 32))], ir.Goto(0x6002)),
                                  (0x6002, [], ir.Return())]),
        0x7000: function(0x7000, [(0x7000, [ir.SetReg(7, ir.Reg(6))], ir.Return())]),
        HANDLER: function(HANDLER, [(HANDLER, [ir.Call(target=0x6000), ir.Call(target=0x7000),
                                               ir.Store(ir.Const(0x104004, 32), ir.Reg(7), 32),
                                               ir.Effect("take_interrupts")], ir.Return())]),
    }


def itself_reads():
    """What the handler of itself() reads, as the core has it"""
    decompile.configure()
    built = itself()
    flow = dataflow.Program(built, types.SimpleNamespace(pointer_writes=[], table_writes=[], pointer_tables={},
                                                         table_targets={}, symbols={}), [HANDLER],
                            signatures.CONTEXT)
    flow.handler_registers = frozenset(range(15))
    flow.solve()
    return sorted(variable[1:] for variable in flow.handler_reads())




# ---- what changes with the option ----

def words():
    """D1 as Sunset Riders' D6: 0x1000 reads its high word and sets it, 0x2000 sets its low word and keeps the high
    one, 0x3000 reads its low byte and sets it, 0x4000 reads its low word, the handler its low byte. Nothing sets
    any part before the main loop's first turn reads it: all three are carried"""
    def function(entry, blocks):
        made = Function(entry, f"f_{entry:04X}")
        for label, statements, end in blocks:
            for statement in statements:
                statement.origin = label
            made.blocks[label] = Block(label, statements, end)
        return made

    def load(bits):
        return ir.Load(ir.Const(0x105000, 32), bits)
    d1 = ir.Reg(1)

    def keeping(keep, value):
        return ir.SetReg(1, ir.op("or", (ir.op("and", (d1, ir.Const(keep, 32)), 32), value), 32))
    return {
        0x200: function(0x200, [(0x200, [], ir.Goto(0x201)),
                                (0x201, [ir.Call(target=0x1000), ir.Call(target=0x2000), ir.Call(target=0x3000),
                                         ir.Call(target=0x4000), ir.Effect("frame_wait")], ir.Goto(0x201))]),
        0x1000: function(0x1000, [(0x1000, [ir.Store(ir.Const(0x104000, 32), ir.op("and", (d1, ir.Const(0xFFFF0000, 32)),
                                                                                     32), 32),
                                            keeping(0xFFFF, ir.op("and", (load(32), ir.Const(0xFFFF0000, 32)), 32))],
                                   ir.Return())]),
        0x2000: function(0x2000, [(0x2000, [keeping(0xFFFF0000, ir.Op("zext", (load(16),), 32))], ir.Return())]),
        0x3000: function(0x3000, [(0x3000, [ir.Store(ir.Const(0x104004, 32), ir.Op("trunc", (d1,), 8), 8),
                                            keeping(0xFFFFFF00, ir.Op("zext", (load(8),), 32))], ir.Return())]),
        0x4000: function(0x4000, [(0x4000, [ir.Store(ir.Const(0x104008, 32), ir.Op("trunc", (d1,), 16), 16)],
                                   ir.Return())]),
        HANDLER: function(HANDLER, [(HANDLER, [ir.Store(ir.Const(0x10400C, 32), ir.Op("trunc", (d1,), 8), 8)],
                                     ir.Return())]),
    }, [0x12345678, 0x9ABCDEF0, 0x0F1E2D3C, 0x4B5A6978, 0x87968574]


def cuts_case():
    """words()' D1, of which the analysis carries the low byte and the high word only (each its own global), with D2,
    read and written whole (best whole), D3, whose low byte, next byte and high word are each written keeping the rest
    and read alone (best the three parts), and D4, whose low word and high word are each read and written apart (best
    0-15 / 16-31). Each routine reads its register before it sets it, the first turn: all its parts are carried"""
    built, inputs = words()

    def function(entry, statements):
        for statement in statements:
            statement.origin = entry
        made = Function(entry, f"f_{entry:04X}")
        made.blocks[entry] = Block(entry, statements, ir.Return())
        return made

    def load(bits, offset=0):
        return ir.Load(ir.Const(0x105000 + offset, 32), bits)

    def keeping(index, keep, value):
        return ir.SetReg(index, ir.op("or", (ir.op("and", (ir.Reg(index), ir.Const(keep, 32)), 32), value), 32))

    def store(address, value, bits=32):
        return ir.Store(ir.Const(address, 32), value, bits)
    d2, d3 = ir.Reg(2), ir.Reg(3)
    built[0x5000] = function(0x5000, [store(0x104100, d2)])
    built[0x5100] = function(0x5100, [ir.SetReg(2, ir.op("add", (load(32), ir.Const(1, 32)), 32))])
    built[0x6000] = function(0x6000, [store(0x104200, ir.op("and", (d3, ir.Const(0xFF, 32)), 32)),
                                      keeping(3, 0xFFFFFF00, ir.Op("zext", (load(8, 4),), 32))])
    built[0x6100] = function(0x6100, [store(0x104204, ir.op("and", (d3, ir.Const(0xFF00, 32)), 32)),
                                      keeping(3, 0xFFFF00FF, ir.op("and", (load(32, 8), ir.Const(0xFF00, 32)), 32))])
    built[0x6200] = function(0x6200, [store(0x104208, ir.op("and", (d3, ir.Const(0xFFFF0000, 32)), 32)),
                                      keeping(3, 0xFFFF, ir.op("and", (load(32, 12), ir.Const(0xFFFF0000, 32)), 32))])
    d4 = ir.Reg(4)
    built[0x7000] = function(0x7000, [store(0x104300, ir.Op("trunc", (d4,), 16), 16),
                                      keeping(4, 0xFFFF0000, ir.Op("zext", (load(16, 16),), 32))])
    built[0x7100] = function(0x7100, [store(0x104304, ir.op("and", (d4, ir.Const(0xFFFF0000, 32)), 32)),
                                      keeping(4, 0xFFFF, ir.op("and", (load(32, 20), ir.Const(0xFFFF0000, 32)), 32))])
    loop = built[0x200].blocks[0x201]
    calls = [ir.Call(target=target) for target in (0x5000, 0x5100, 0x6000, 0x6100, 0x6200, 0x7000, 0x7100)]
    for call in calls:
        call.origin = 0x201
    loop.statements = loop.statements[:-1] + calls + loop.statements[-1:]
    return built, inputs


def joins_case():
    """What check_sprite_collision (047226) leaves in D5 for boss_stomp_hit_check (021402) to add to a position: the
    byte a callee sets (0x1000 reads it before the first turn sets it: carried) and the rest of the register, which
    the function (0x2000) loads for itself. It reads the whole of it twice, calls again and reads it, sets a word
    and reads it, and has it read at a branch and in a push; 0x3000 hands what it loaded to a callee and reads the
    whole after, 0x4000 reads the whole with the byte one call has set and the other has not"""
    def function(entry, blocks):
        made = Function(entry, f"f_{entry:04X}")
        for label, statements, end in blocks:
            for statement in statements:
                statement.origin = label
            made.blocks[label] = Block(label, statements, end)
        return made

    def load(bits, offset=0):
        return ir.Load(ir.Const(0x105000 + offset, 32), bits)

    def store(address, value, bits=32):
        return ir.Store(ir.Const(address, 32), value, bits)
    d5, d6 = ir.Reg(5), ir.Reg(6)
    low = ir.Op("trunc", (d5,), 8)

    def keeping(index, keep, value):
        return ir.SetReg(index, ir.op("or", (ir.op("and", (ir.Reg(index), ir.Const(keep, 32)), 32), value), 32))
    temp = ir.Temp("way", 32)
    return {
        0x200: function(0x200, [(0x200, [], ir.Goto(0x201)),
                                (0x201, [ir.Call(target=0x1000), ir.Call(target=0x2000), ir.Call(target=0x3000),
                                         ir.Call(target=0x4000), ir.Call(target=0x5000), ir.Call(target=0x2100),
                                         ir.Effect("frame_wait")],
                                 ir.Goto(0x201))]),
        # reads the byte, sets it from memory (what the callee leaves)
        0x1000: function(0x1000, [(0x1000, [store(0x104000, low, 8), keeping(5, 0xFFFFFF00,
                                                                             ir.Op("zext", (load(8, 0),), 32))],
                                   ir.Return())]),
        # D5 loaded whole, the byte from a call, whole reads, a call, a whole read, a word set, a read
        0x2000: function(0x2000, [(0x2000, [ir.SetReg(5, load(32, 4)), ir.Call(target=0x1000),
                                            store(0x104004, d5), store(0x104008, ir.op("add", (d5, ir.Const(1, 32)), 32)),
                                            ir.SetTemp(temp, load(32, 8))],
                                   ir.Branch(ir.op("eq", (ir.op("and", (temp, ir.Const(1, 32)), 32), ir.Const(0, 32)),
                                               1), 0x2001, 0x2002)),
                                  (0x2001, [ir.Call(target=0x1000), store(0x10400C, d5)], ir.Goto(0x2002)),
                                  (0x2002, [store(0x104010, d5), keeping(5, 0xFFFF0000, ir.Op("zext", (load(16, 12),), 32)),
                                            store(0x104014, d5), ir.SetStack(-4, d5, 32)], ir.Return())]),
        # the whole read, a call that sets the byte, the whole read again (the copy is made again), the register's own
        # bits changed and the whole read (it is a new value: nothing to join), another call and a read
        0x2100: function(0x2100, [(0x2100, [ir.SetReg(5, load(32, 32)), ir.Call(target=0x1000), store(0x104038, d5),
                                            ir.Call(target=0x1000), store(0x10403C, d5), store(0x104040, d5),
                                            keeping(5, 0xFFFFFF00, ir.op("and", (load(32, 36), ir.Const(0xFF00, 32)),
                                                                          32)),
                                            store(0x104044, d5), ir.Call(target=0x1000), store(0x104048, d5)],
                                   ir.Return())]),
        # D5's high part loaded, the whole pushed and read, with a byte of D6 joined the same way
        0x3000: function(0x3000, [(0x3000, [ir.SetReg(5, ir.op("and", (load(32, 16), ir.Const(0xFFFFFF00, 32)), 32)),
                                            ir.SetReg(6, load(32, 20)), ir.Call(target=0x6000),
                                            ir.SetStack(-8, d5, 32), store(0x104018, d5), store(0x10401C, d6),
                                            ir.Call(target=0x1000), store(0x104020, ir.op("add", (d5, d6), 32))],
                                   ir.Return())]),
        # the byte of D6 a callee sets (carried), D6's rest of its own
        0x6000: function(0x6000, [(0x6000, [store(0x104024, ir.Op("trunc", (d6,), 8), 8),
                                            keeping(6, 0xFFFFFF00, ir.Op("zext", (load(8, 24),), 32))], ir.Return())]),
        # a function that reads D5 whole with what the callers left in the byte
        0x4000: function(0x4000, [(0x4000, [store(0x104028, d5)], ir.Return())]),
        0x5000: function(0x5000, [(0x5000, [ir.SetReg(5, load(32, 28)), ir.Call(target=0x6000), store(0x10402C, d5),
                                            store(0x104030, d6)], ir.Return())]),
        HANDLER: function(HANDLER, [(HANDLER, [store(0x104034, low, 8)], ir.Return())]),
    }, [0x12345678, 0x9ABCDEF0, 0x0F1E2D3C, 0x4B5A6978, 0x87968574, 0x01020304, 0xFFEEDDCC]


SHAPES = {"d1": [(0,), (2,)], "d2": [(0, 1, 2)], "d3": [(0,), (1,), (2,)], "d4": [(0, 1), (2,)]}
CHOSEN = []
_part_auto = decompile.part_auto


def recording(analysis, groups):
    found = _part_auto(analysis, groups)
    CHOSEN.append({decompile.cpu.M68000.register_names[index]: layout for (index, _), layout in found.items()})
    return found


decompile.part_auto = recording


def nodes(node):
    yield node
    if isinstance(node, ir.Op):
        for arg in node.args:
            yield from nodes(arg)
    elif isinstance(node, ir.Load):
        yield from nodes(node.address)


def is_global(node):
    return isinstance(node, ir.Reg) and node.index >= decompile.VIRTUAL_BASE


def is_join(statement):
    """"R = (R & ~bits) | (G & bits)": a register's own bits and the part of a global"""
    value = statement.value
    return isinstance(value, ir.Op) and value.name == "or" and len(value.args) == 2 \
        and all(isinstance(arg, ir.Op) and arg.name == "and" for arg in value.args) \
        and value.args[0].args[0] == ir.Reg(statement.index) and is_global(value.args[1].args[0])


def is_mixed(node):
    """"(X & ~bits) | (G & bits)": a part of a global put in the value of something that is not it (noise_report's
    partial write that mixes two values), where it is read and not where a register takes it in place"""
    if not (isinstance(node, ir.Op) and node.name == "or" and len(node.args) == 2):
        return False
    first, second = node.args
    return isinstance(first, ir.Op) and first.name == "and" and isinstance(first.args[1], ir.Const)         and not is_global(first.args[0]) and isinstance(second, ir.Op) and second.name == "and"         and is_global(second.args[0]) and isinstance(second.args[1], ir.Const)         and first.args[1].value == ~second.args[1].value & MASK


def forms(built):
    """What the IR has of the globals once through(): 'keeping writes', a write of a global that keeps part of it
    ("g = (g & k) | v", noise_report's partial writes), 'plain writes' the others; 'reads', every read of one (its
    context_registers) but the kept part of a keeping write; 'joined reads', a part of a global ORed with something
    else ("(d1 & ~0xFFu) | (g & 0xFFu)")"""
    found = Counter()
    for function in built.values():
        for block in function.blocks.values():
            for statement in block.statements + [block.end]:
                skip = None
                if isinstance(statement, ir.SetReg) and statement.index >= decompile.VIRTUAL_BASE:
                    value = statement.value
                    keeps = isinstance(value, ir.Op) and value.name == "or" and isinstance(value.args[0], ir.Op) \
                        and value.args[0].name == "and" and value.args[0].args[0] == ir.Reg(statement.index)
                    found["keeping writes" if keeps else "plain writes"] += 1
                    skip = value.args[0].args[0] if keeps else None
                    if keeps:
                        value = value.args[1]
                    expressions = [value]
                else:
                    expressions = ir.statement_expressions(statement)
                if isinstance(statement, ir.SetReg) and statement.index < decompile.VIRTUAL_BASE \
                        and is_join(statement):
                    found["joins in place"] += 1
                for expression in expressions:
                    for node in nodes(expression):
                        if node is not getattr(statement, "value", None) or not isinstance(statement, ir.SetReg)                                 or not is_join(statement):
                            if is_mixed(node):
                                found["mixed joins"] += 1
                        if is_global(node) and node is not skip:
                            found["reads"] += 1
                        if isinstance(node, ir.Op) and node.name == "or" and any(
                                isinstance(arg, ir.Op) and arg.name == "and" and is_global(arg.args[0])
                                for arg in node.args):
                            found["joined reads"] += 1
    return found


def compare(built, inputs, put_back, cuts, reads=False, parts=False, joins=False):
    """("same" or "differ" or "stopped", copies written, copies the C keeps, text, forms of the IR)"""
    expected = stores_of(Lifted(copy.deepcopy(built), inputs), 0x200)
    changed = copy.deepcopy(built)
    result = through(changed, put_back, cuts, reads, parts, joins)
    if isinstance(result, str):
        return "stopped", 0, 0, result, Counter()
    found, flow, written, kept, _ = result
    shapes = forms(changed)
    compare.built = changed
    # (the C's run stops at another step: what both wrote until the first did)
    machine = AsC(changed, inputs, found, flow)
    machine.LIMIT = 2 * Machine.LIMIT
    got = stores_of(machine, 0x200)
    length = min(len(expected), len(got))
    if expected[:length] == got[:length] and (length or not expected):
        return "same", written, kept, f"{length} stores", shapes
    first = next((n for n in range(length) if expected[n] != got[n]), length)
    return "differ", written, kept, f"store {first} of {length}: {expected[first:first + 1]} {got[first:first + 1]}", \
        shapes


def dump_text(built, found):
    lines = []
    for entry in sorted(built):
        function = built[entry]
        lines.append(f"function {entry:04X} {sorted(getattr(function, 'preserved', ()))} params {sorted(map(repr, found[entry].params))} results {sorted(map(repr, found[entry].results))}")
        for label in sorted(function.blocks, key=repr):
            block = function.blocks[label]
            lines += [f"  {label!r}"] + [f"    {statement!r}" for statement in block.statements] \
                + [f"    end {block.end!r}"]
    return lines


def dump():
    """The IR (and signatures) of made-up programs through carry() and the clean up, in each layout of the globals'
    parts, with the option off (or on, with --on): the same text from two cores is the same IR"""
    lines = []
    cases = [(f"made_up {seed}", lambda seed=seed: made_up(seed, seed % 2 == 1)[0], seed % 3 != 0, seed % 2 == 0,
              seed % 4 < 2) for seed in range(PROGRAMS)]
    cases += [(f"by_hand {options} {cuts}", lambda options=options: by_hand(**options)[0], True, cuts, True)
              for options in ({}, {"outer_saves": True}, {"tail": True}, {"waits": True}) for cuts in (False, True)]
    cases += [(f"jobs {where} {cuts}", lambda where=where: jobs(where=where)[0], True, cuts, True)
              for where in ("own", "before", "after", "called", "kept") for cuts in (False, True)]
    cases += [(name, lambda make=make: make()[0], True, cuts, True)
              for name, make in (("words", words), ("cuts_case", cuts_case), ("joins_case", joins_case))
              for cuts in (False, True)]
    stopped = 0
    for layout, parts in MODES:
        for name, make, put_back, cuts, reads in cases:
            built = make()
            result = through(built, put_back, cuts, reads, parts, DUMP_ON)
            lines.append(f"== {layout} {name}")
            if isinstance(result, str):
                stopped += 1
                lines.append("stopped: " + result)
                continue
            lines += dump_text(built, result[0])
    (out / "dump.txt").write_text(chr(10).join(lines) + chr(10), encoding="utf-8")
    print(f"{len(cases) * len(MODES)} programs ({stopped} stopped), {len(lines)} lines: {out / 'dump.txt'}")
    return 0


GROUPED = {"d1": ((0, 1),), "d5": ((0, 1),), "a0": ((1, 2),)}
MODES = (("off", False), ("each part", True), (f"grouped {GROUPED}", GROUPED), ("auto", "auto"))


def main():
    if DUMP:
        return dump()
    bad = 0
    # (the programs with the option off and on, in each layout: what the lifted program writes, the C as well)
    print("joins_case (D5's byte set by a callee, the rest of its own; reads of the whole), put back, cuts, reads on:")
    for cuts in (False, True):
        for name, parts in MODES:
            built, inputs = joins_case()
            off = compare(built, inputs, True, cuts, True, parts, False)
            built, inputs = joins_case()
            on = compare(built, inputs, True, cuts, True, parts, True)
            print(f"  cuts {cuts}, {name}: off {off[0]} {dict(off[4])}; on {on[0]} ({on[3][:60]}) {dict(on[4])}")
            bad += on[0] != off[0] or off[0] == "differ"
            if parts is True and cuts:
                for entry in (0x2000, 0x3000):
                    for block in compare.built[entry].blocks.values():
                        for statement in block.statements:
                            print(f"      {entry:04X} {statement!r}"[:230])
    print("the other cases, off and on (each part / grouped / auto):")
    cases = [("words", words)] + [(f"cuts_case", cuts_case)] + [
        (f"by hand {options}", (lambda options=options: by_hand(**options)))
        for options in ({}, {"outer_saves": True}, {"read_after": False}, {"tail": True}, {"entry_loop": True},
                        {"waits": True})] + [
        (f"jobs {options}", (lambda options=options: jobs(**options)))
        for options in [{"where": where, **more} for where in ("own", "before", "after", "called", "kept")
                        for more in ({}, {"nested": True}, {"trap": True}, {"waits": "down"}, {"bare": True})]]
    for name, make in cases:
        said = Counter()
        for cuts in (False, True):
            for _, parts in MODES[1:]:
                off = compare(*make(), True, cuts, True, parts, False)
                on = compare(*make(), True, cuts, True, parts, True)
                said[f"{off[0]}->{on[0]}"] += 1
                bad += on[0] != off[0] and off[0] != "differ" or on[0] == "differ" and off[0] != "differ"
        if not name.startswith("jobs") or "own" in name:
            print(f"  {name}: {dict(said)}")
        else:
            bad += 0
    # the random programs, with the game's settings (cuts, waits, the handlers' reads, put back) and others
    for cuts, waits, reads, count in ((True, True, True, PROGRAMS), (False, False, False, PROGRAMS // 3),
                                      (True, False, True, PROGRAMS // 3), (False, True, True, PROGRAMS // 3)):
        totals = {name: Counter() for name, _ in MODES}
        shapes = {name: [Counter(), Counter()] for name, _ in MODES}
        worst, newly = [], []
        for seed in range(count):
            built, inputs = made_up(seed, waits)
            for name, parts in MODES:
                off = compare(built, inputs, True, cuts, reads, parts, False)
                on = compare(built, inputs, True, cuts, reads, parts, True)
                totals[name][f"{off[0]}->{on[0]}"] += 1
                if on[0] == "differ" and off[0] != "differ":
                    worst.append((name, seed, on[3]))
                if on[0] == "stopped" and off[0] != "stopped":
                    newly.append((name, seed, on[3][:150]))
                if off[0] == on[0] == "same":
                    shapes[name][0] += off[4]
                    shapes[name][1] += on[4]
        print(f"{count} made-up programs, cuts {cuts}, waits {waits}, handlers' reads {reads} (off->on):")
        for name, _ in MODES:
            off, on = shapes[name]
            print(f"  {name}: {dict(totals[name])}; joined reads in expressions {off['mixed joins']} -> {on['mixed joins']}, "
                  f"joins in place {off['joins in place']} -> {on['joins in place']}, "
                  f"keeping writes {off['keeping writes']} -> {on['keeping writes']}")
        for name, seed, text in worst[:8]:
            print(f"    differs with the option only: {name}, seed {seed}: {text}")
        for name, seed, text in newly[:8]:
            print(f"    stops with the option only: {name}, seed {seed}: {text}")
        bad += len(worst) + len(newly)
    print("FAILED" if bad else "all the checks passed")
    return 1 if bad else 0


READS = True
if __name__ == "__main__":
    sys.exit(main())
