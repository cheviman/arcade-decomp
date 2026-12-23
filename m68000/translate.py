# license:BSD-3-Clause
# copyright-holders:Sebastian Toyos
"""
Name:        translate.py
Description: translates a 68000 program into C, one C function per function and an instruction at a time:
             the translation scaffold of a game on a 68000
Version:     0.3.0
Created:     29-10-2026
Modified:    22-12-2026
Author:      Sebastian Toyos

Usage: python tools/recompile.py [rom folder or .zip]   (the core's recompile.py runs this when the game's
       profile says TRANSLATOR = "m68000.translate")
Writes build/generated/: program.h, program_NN.c and entries.c. Nothing it writes may be redistributed: it is
the game's code, translated from the user's own ROM.

The program is what the static analysis finds (m68000/analysis.py and symbols.txt, no traces). A function
starts at each vector's handler, at each target of a call, at each place a jump or a call through a register
can go (what the analysis follows the address registers to: the tables of handlers, the addresses loaded
before), at each entry of a table of code, and at each func or code line of symbols.txt; code reached from
none of them starts one of its own. Every instruction becomes the C of its IR (m68000/lift.py, written by
m68000/emit_c.py), so the C does what MAME's 68000 core does, bus cycle by bus cycle; the C of the
instructions that change the flow is written here:
  - a branch or a jump to a fixed place is a goto inside the function, or a tail call to another function;
  - a call (BSR, JSR) pushes the return address, as the 68000 does, and calls the C of its target (a call
    through a register asks the runtime for it); the runtime keeps the return addresses the calls wait for,
    and a call that comes back somewhere else (the callee dropped its return address, or went back through
    a register) returns from the caller too, until the function waiting for that address takes it up;
  - a return (RTS, RTR, RTE) leaves where it popped in cpu.pc and returns from the C function;
  - a jump through a register asks the runtime: to a return address a call waits for, it is a return; to
    the start of a function, a tail call.
The board's frame runs where the game's main loop idles (the profile's FRAME_WAIT: the instruction that
finds nothing to do, where the runtime moves the board to its next VBLANK when the program idles) and at each
of its OTHER_FRAME_WAITS, and an interrupt the board raised is taken after that instruction, as MAME's core
takes it; after an instruction that writes the status register too, which may unmask one. Instructions take
no time.

With the profile's TIMED, they do: a board whose CPUs work on the same memory at once has to run them in turns, and
what each has done by the end of a turn is part of what the game does. Each instruction then takes its cycles off its
CPU's turn (m68000/cycles.py) and starts with M68K_STEP, where the runtime takes the interrupts and sets the CPU aside
when its turn is over; there are no frame waits. A turn ends between two instructions. A return to a place that no
call waits for (the program pushed it itself) is a jump there, which the runtime does, so what is pushed that way
starts a function too.

The other settings of the profile it reads, for a board with several programs: SYMBOLS (the file with the names),
GENERATED (the folder to write), FUNCTION_PREFIX (before every function's name, and of the table of functions) and
GENERATED_PREAMBLE (C at the top of each file, before the runtime's headers).
"""
import importlib
import sys
from pathlib import Path

import game_profile  # noqa: E402  (the game's: its root, its ROM set, its settings)
import recompile  # noqa: E402  (the V60's scaffold: how functions are split, named and shared)
from v60 import ir  # noqa: E402

from . import cycles  # noqa: E402
from . import disassembler as dis  # noqa: E402
from . import emit_c  # noqa: E402
from . import lift  # noqa: E402

# the static analysis: the profile's ANALYSIS (the core's, or the core's with a compiler's ways), as the
# disassembly and the coverage take it
analysis = importlib.import_module(getattr(game_profile, "ANALYSIS", "m68000.analysis"))

ROOT = game_profile.ROOT
FUNCTIONS_PER_FILE = 120
VECTORS = range(1, 48)
# the main loop's idle point: the instruction that finds nothing to do (TMNT: 0013CE, the empty command queue),
# where the runtime asks whether the program is idle (program_frame_wait); or a tuple of the backward branches
# (or bra) of the loops that wait until an interrupt changes what they read (Spinball: the frame count, the
# requests the VBLANK serves, a timer it counts down), where the runtime asks the game whether the program has
# nothing to do when it takes the branch (program_frame_wait_at(BRANCH): a loop that only reads and tests always)
# and moves the board on if so; the interrupt comes after the loop's first instruction, as MAME's core takes one
# raised before an instruction after it
FRAME_WAIT = getattr(game_profile, "FRAME_WAIT", None)
FRAME_WAITS = () if FRAME_WAIT is None else (FRAME_WAIT,) if isinstance(FRAME_WAIT, int) else tuple(FRAME_WAIT)
SPIN_WAITS = isinstance(FRAME_WAIT, (tuple, list))
# where else the program waits for what only a frame changes ({the instruction that reads it: its name in the
# decompiled C}, none by default: m68000/function.py). Each is as the main loop's idle point, not a branch: before the
# instruction the runtime asks whether the program is idle there (program_frame_wait_at(ADDRESS)), and an interrupt
# comes after it
OTHER_FRAME_WAITS = dict(getattr(game_profile, "OTHER_FRAME_WAITS", {}))
# the game's code the board's runtime puts its own in place of: {start: (the runtime's function, where the
# game's code goes on)} (TMNT: the boot's ROM test, which sums chips the game does not have)
REPLACED_CODE = getattr(game_profile, "REPLACED_CODE", {})
TIMED = getattr(game_profile, "TIMED", False)
FUNCTION_PREFIX = getattr(game_profile, "FUNCTION_PREFIX", "")
GENERATED = Path(getattr(game_profile, "GENERATED", ROOT / "build" / "generated"))
GENERATED_PREAMBLE = getattr(game_profile, "GENERATED_PREAMBLE", "")

HEADER = f"""/*
 * Generated by tools/recompile.py from the user's own ROM. Do not redistribute.
 * {game_profile.ROM_SET_TITLE}: {game_profile.CPU} program translated to C.
 */
"""


def key(address):
    return address & 0xFFFFFF


def const(value):
    return f"0x{value & 0xFFFFFFFF:06X}u"


def pushed_code(instruction):
    """The address of its own program that an instruction leaves in the stack to go back to, or None: a pea's, or a
    constant written over a return address (an interrupt's too, to leave what it came into)"""
    first, last = (instruction.operands[0], instruction.operands[-1]) if instruction.operands else (None, None)
    if instruction.mnemonic == "pea" and first.mode in ("pc_disp", "abs_long", "abs_short"):
        return key(first.value)
    if instruction.mnemonic == "move" and instruction.size == "l" and first.mode == "immediate" \
            and last.mode in ("indirect", "disp", "predec") and last.reg in ("A7", "a7", "sp"):
        return key(first.value)
    return None


class Unsupported(Exception):
    """An instruction the translator cannot write."""


class Found(analysis.Analysis):
    """The static analysis, keeping where the jumps and calls through registers can go"""

    def reset(self):
        super().reset()
        self.computed_targets = set()
        self.in_computed = False
        self.table_targets = set()      # entered between walks: symbols.txt's tables of code
        self.walking = False

    def walk(self, address):
        self.walking = True
        try:
            super().walk(address)
        finally:
            self.walking = False

    def computed(self, instruction, state, block):
        self.in_computed = True
        try:
            super().computed(instruction, state, block)
        finally:
            self.in_computed = False

    def enter(self, address, state=None, kind=None):
        if self.in_computed:
            self.computed_targets.add(address & 0xFFFFFF)
        elif not self.walking:
            self.table_targets.add(address & 0xFFFFFF)
        super().enter(address, state, kind)


class Program(recompile.Program):
    """The analysed 68000 program, split into functions ready to be written as C."""

    def __init__(self, image, symbols):
        self.image = image
        self.mem = dis.FlatMemory(image)
        self.symbols = symbols
        self.analysis = Found(image, symbols)
        self.analysis.run()
        instructions = self.analysis.instructions

        entries = set(self.analysis.functions) | self.analysis.computed_targets
        for vector in VECTORS:
            entries.add(key(self.mem.r32(4 * vector)))
        for table in self.analysis.code_tables.values():
            entries.update(table)
        for table in self.analysis.field_tables.values():
            entries.update(table)
        entries.update(address for address, symbol in symbols.items() if symbol.kind in ("func", "code"))
        if TIMED:
            entries.update(pushed_code(instruction) for instruction in instructions.values())
            # and what the analysis reads from tables, whether something in the code goes there too or not
            entries.update(self.analysis.table_targets)
        self.entries = {address for address in entries if address in instructions}

        self.bodies = {entry: self.walk(entry) for entry in sorted(self.entries)}
        # code that no function reaches gets an entry of its own
        covered = set().union(*self.bodies.values())
        self.orphans = sorted(address for address in instructions if address not in covered)
        while True:
            covered = set().union(*self.bodies.values())
            starts = [address for address in self.orphans if address not in covered]
            if not starts:
                break
            self.entries.add(starts[0])
            self.bodies[starts[0]] = self.walk(starts[0])
        self.split_shared_code()
        self.names = {entry: FUNCTION_PREFIX + name for entry, name in self.choose_names().items()}
        # where an interrupt raised at a frame wait is taken: after that instruction, or with spin waits after the
        # first instruction of the loop
        self.wait_points = set(FRAME_WAITS) if not SPIN_WAITS else {
            key(instructions[wait].target) for wait in FRAME_WAITS if wait in instructions}
        self.wait_points |= set(OTHER_FRAME_WAITS)

    def successors(self, instruction):
        """Addresses execution can go on at inside the same function"""
        flow = instruction.flow
        following = []
        if flow in (dis.FLOW_NORMAL, dis.FLOW_BRANCH, dis.FLOW_CALL):
            following.append(key(instruction.address + instruction.length))
        if flow in (dis.FLOW_BRANCH, dis.FLOW_JUMP) and instruction.target is not None:
            following.append(key(instruction.target))
        if TIMED:
            # (an error's way can go on into bytes that are no instruction: the runtime stops there)
            following = [address for address in following if address in self.analysis.instructions]
        return following


class FunctionWriter:
    """Writes one 68000 function as one C function."""

    def __init__(self, program, entry):
        self.program = program
        self.entry = entry
        self.body = program.bodies[entry]
        self.labels = set()

    def transfer(self, target):
        """C that sends execution to 'target': a goto inside this function, or a tail call."""
        target = key(target)
        if TIMED and target not in self.program.analysis.instructions:
            return f"{{ m68k_no_code({const(target)}); return; }}"
        if target != self.entry and target in self.program.entries:
            return f"{{ {self.program.names[target]}(); return; }}"
        if target not in self.body:
            raise Unsupported(f"jump to {target:06X}, outside function {self.entry:06X}")
        self.labels.add(target)
        return f"goto L_{target:06X};"

    def call(self, control, next_address, address, printer):
        """A call: the return address is pushed (the lifted statements did), the callee runs, and execution
        goes on here if it came back to the return address"""
        lines = [f"m68k_calls_push({const(next_address)});"]
        if control.target is not None:
            target = key(control.target)
            if target not in self.program.entries:
                raise Unsupported(f"call to {target:06X}, which starts no function")
            lines.append(f"{self.program.names[target]}();")
        else:
            lines.append(f"m68k_call({printer.expr(control.address)}, {const(address)});")
        lines.append(f"if (!m68k_returned_to({const(next_address)}, {const(address)})) return;")
        return lines

    def timed_lines(self, instruction, printer):
        """(the C before the instruction's, before the way a branch does not go, before the way it goes)"""
        name = instruction.mnemonic
        lines = [f"M68K_STEP({const(instruction.address)});"]
        if name in ("bcc", "dbcc"):
            going_on, taken, ran_out = cycles.branch_costs(instruction)
            other = f"cpu.left -= {going_on};"
            if ran_out:
                condition = printer.expr(lift.condition_of(instruction.condition))
                other = f"cpu.left -= ({condition}) ? {going_on} : {ran_out};"
            return lines, [other], [f"cpu.left -= {taken};"]
        base, extra = cycles.cost(instruction)
        if extra == "scc":
            extra = f"(({printer.expr(lift.condition_of(instruction.condition))}) ? 2 : 0)"
        lines.append(f"cpu.left -= {base}{f' + {extra}' if extra else ''};")
        return lines, [], []

    def instruction_lines(self, instruction):
        address = instruction.address
        next_address = key(address + instruction.length)
        if address in REPLACED_CODE:
            # the runtime's code in place of the game's, which goes on where the game's would
            function, resume = REPLACED_CODE[address]
            return ["{", f"\t{function}();", f"\t{self.transfer(resume)}", "}"]
        try:
            lifter = lift.lift(instruction)
        except lift.Unsupported as problem:
            raise Unsupported(str(problem)) from problem
        printer = emit_c.Printer()
        lines, going_on, going_there = self.timed_lines(instruction, printer) if TIMED else ([], [], [])
        writes_sr = False
        for statement in lifter.statements:
            if isinstance(statement, ir.Effect) and statement.name == "exception_if":
                condition, vector, pc = statement.args
                take = f"if (!m68k_exception({vector.value}u, {const(pc.value)}, {const(address)})) return;"
                body = [take, self.transfer(pc.value)]
                if isinstance(condition, ir.Const):
                    lines += body
                else:
                    lines += [f"if ({printer.expr(condition)})", "{"] + [f"\t{line}" for line in body] + ["}"]
                continue
            if isinstance(statement, ir.Effect) and statement.name == "write_sr":
                writes_sr = True
            if TIMED and isinstance(statement, ir.Effect) and statement.name == "stop":
                lines.append(f"m68k_stop({printer.expr(statement.args[0])}, {const(next_address)});")
                continue
            lines.append(printer.statement(statement))

        control = lifter.control
        if control.kind == "goto" and SPIN_WAITS and address in FRAME_WAITS:
            # the loop goes round: the board moves on to its next frame if the program has nothing to do
            lines += [f"program_frame_wait_at({const(address)});", self.transfer(control.target)]
        elif control.kind == "goto":
            lines.append(self.transfer(control.target))
        elif control.kind == "branch" and SPIN_WAITS and address in FRAME_WAITS:
            # the loop goes round: the program has nothing to do, and the board moves on to its next frame
            lines += [f"if ({printer.expr(control.condition)})", "{", f"\tprogram_frame_wait_at({const(address)});",
                      f"\t{self.transfer(control.target)}", "}"]
        elif control.kind == "branch" and TIMED:
            lines += [f"if ({printer.expr(control.condition)})", "{"]
            lines += [f"\t{line}" for line in going_there + [self.transfer(control.target)]] + ["}"] + going_on
        elif control.kind == "branch":
            lines += [f"if ({printer.expr(control.condition)})", f"\t{self.transfer(control.target)}"]
        elif control.kind == "call":
            lines += self.call(control, next_address, address, printer)
        elif control.kind == "jump":
            lines += [f"m68k_jump({printer.expr(control.address)}, {const(address)});", "return;"]
        elif control.kind == "return":
            lines += [f"cpu.pc = {printer.expr(control.address)};", "return;"]
        elif not TIMED and (writes_sr or address in self.program.wait_points):
            # an interrupt the board raised (or one the new mask lets through) comes after the instruction
            lines.append(f"m68k_take_interrupts({const(next_address)});")
        if address in FRAME_WAITS and not SPIN_WAITS:
            # the main loop finds nothing to do: the board moves on to its next frame
            lines.insert(0, "program_frame_wait();")
        if address in OTHER_FRAME_WAITS:
            lines.insert(0, f"program_frame_wait_at({const(address)});")
        if not lines:
            return ["/* nothing to do */"]
        if len(lines) == 1:
            return lines
        return ["{"] + [f"\t{line}" for line in lines] + ["}"]

    def write(self):
        order = [self.entry] + sorted(address for address in self.body if address != self.entry)
        chunks = []
        for position, address in enumerate(order):
            instruction = self.body[address]
            lines = [f"/* {address:06X}  {instruction.text} */"]
            lines += self.instruction_lines(instruction)
            if instruction.flow in (dis.FLOW_NORMAL, dis.FLOW_BRANCH, dis.FLOW_CALL):
                following = key(address + instruction.length)
                upcoming = order[position + 1] if position + 1 < len(order) else None
                if following != upcoming or following in self.program.entries:
                    lines.append(self.transfer(following))
            chunks.append((address, lines))

        text = [f"void {self.program.names[self.entry]}(void)", "{"]
        for address, lines in chunks:
            if address in self.labels:
                text.append(f"L_{address:06X}:")
            text += [f"\t{line}" for line in lines]
        text.append("}")
        return "\n".join(text)


def main(arguments):
    if FRAME_WAIT is None and not TIMED:
        raise SystemExit("game_profile.py: no FRAME_WAIT (the main loop's idle point)")
    source = Path(arguments[0]) if arguments else ROOT / "rom"
    image = game_profile.rom.build_program(game_profile.rom.load_set(source))
    symbols = analysis.load_symbols(getattr(game_profile, "SYMBOLS", ROOT / "symbols.txt"))
    program = Program(image, symbols)
    for wait in FRAME_WAITS:
        if wait not in program.analysis.instructions:
            raise SystemExit(f"game_profile.py: FRAME_WAIT {wait:06X} is no instruction of the program")
        instruction = program.analysis.instructions[wait]
        if SPIN_WAITS and (instruction.flow not in (dis.FLOW_BRANCH, dis.FLOW_JUMP) or instruction.target is None
                           or key(instruction.target) >= wait):
            raise SystemExit(f"game_profile.py: FRAME_WAIT {wait:06X} is no branch back to a loop")
    for wait in OTHER_FRAME_WAITS:
        instruction = program.analysis.instructions.get(wait)
        if instruction is None or instruction.flow != dis.FLOW_NORMAL and not (TIMED and instruction.flow == dis.FLOW_JUMP):
            raise SystemExit(f"game_profile.py: OTHER_FRAME_WAITS {wait:06X} is no instruction of the program that "
                             "goes on to the next one")

    out_dir = GENERATED
    out_dir.mkdir(parents=True, exist_ok=True)
    for old in out_dir.glob("program_*.c"):
        old.unlink()

    entries = sorted(program.entries)
    prototypes = [f"void {program.names[entry]}(void);" for entry in entries]
    (out_dir / "program.h").write_text(
        HEADER + f"#ifndef {game_profile.GUARD}_PROGRAM_H\n#define {game_profile.GUARD}_PROGRAM_H\n\n"
        + ("" if TIMED else f"#define PROGRAM_FRAME_WAIT {const(FRAME_WAIT)}\n\n" if isinstance(FRAME_WAIT, int) else
           "/* the frame waits: the branches of the loops that spin (program_frame_wait_at) */\n"
           + "".join(f"#define PROGRAM_FRAME_WAIT_{wait:06X} {const(wait)}\n" for wait in FRAME_WAITS) + "\n")
        + ("/* the waits for a frame other than the main loop's (program_frame_wait_at) */\n"
           + "".join(f"#define PROGRAM_FRAME_WAIT_{wait:06X} {const(wait)}\n" for wait in sorted(OTHER_FRAME_WAITS))
           + "\n" if OTHER_FRAME_WAITS else "")
        + "".join(f"void {function}(void);    /* the runtime's, in place of {start:06X} */\n"
                  for start, (function, _) in sorted(REPLACED_CODE.items()))
        + "\n" + "\n".join(prototypes) + "\n\n#endif\n",
        encoding="ascii")

    failures = []
    for number, first in enumerate(range(0, len(entries), FUNCTIONS_PER_FILE)):
        functions = []
        for entry in entries[first:first + FUNCTIONS_PER_FILE]:
            try:
                functions.append(FunctionWriter(program, entry).write())
            except Unsupported as problem:
                failures.append((entry, str(problem)))
        text = HEADER + GENERATED_PREAMBLE + '#include "m68000/registers.h"\n#include "m68000/ops.h"\n#include "program.h"\n\n'
        (out_dir / f"program_{number:02}.c").write_text(text + "\n\n".join(functions) + "\n", encoding="ascii")

    table_name = f"{FUNCTION_PREFIX}code" if FUNCTION_PREFIX else "m68k_code"
    table = [f"\t{{ {const(entry)}, {program.names[entry]} }}," for entry in entries]
    (out_dir / "entries.c").write_text(
        HEADER + '#include "m68000/code.h"\n#include "program.h"\n\nconst m68k_code_entry ' + table_name + '_entries[] =\n{\n'
        + "\n".join(table) + f"\n}};\n\nconst size_t {table_name}_entry_count = {len(entries)};\n", encoding="ascii")

    instructions = sum(len(body) for body in program.bodies.values())
    print(f"functions:      {len(entries)}")
    print(f"instructions:   {instructions} written ({len(program.analysis.instructions)} distinct)")
    print(f"orphan starts:  {len(program.orphans)}")
    print(f"not translated: {len(failures)}")
    for entry, problem in failures[:20]:
        print(f"  {entry:06X}  {problem}")
    print(f"Output: {out_dir}")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
