# license:BSD-3-Clause
# copyright-holders:Sebastian Toyos
"""
Name:        function.py
Description: the 68000 program split into functions, and each one as a control-flow graph of IR blocks for the
             decompiler
Version:     0.6.1
Created:     29-10-2026
Modified:    23-12-2026
Author:      Sebastian Toyos

Program takes what the static analysis finds (m68000/analysis.py, symbols.txt, no traces) and splits it into
functions as the translation scaffold does (m68000/translate.py): a function starts at each vector's handler, at
each target of a call, at each place a jump or a call through a register can go (the tables of handlers, the
addresses loaded before), at each func or code line of symbols.txt, and where code that two functions run into
is long enough to be written once. Builder lifts every instruction (m68000/lift.py for the data, here for the
control) into the decompiler's blocks (decompiler/function.py), with the 68000's ways of calling and returning
said as calls and returns, as the C has them:
  - BSR and JSR are calls: the return address they push is the call itself; RTS is a return;
  - a jump or call through a register goes to the places the analysis finds the register can hold: a switch on
    the address (each case a tail call), or a call with those choices;
  - code that keeps its return address in a register, with no stack (a game's boot, before it has tested its
    RAM: "lea back, A6; bra test" and "jmp (A6)" at the test's end), is a call and a return too: the routine is a
    function, the code at 'back' goes on in its caller;
  - an exception an instruction may take (a division by zero, CHK) is a call of the vector's handler on that
    condition; the check of a privileged instruction in user mode is left out where the program runs it in
    supervisor mode only (the reset and the interrupt handlers: the profile's SUPERVISOR_CODE). With the profile's
    TRAP_STATUS, a TRAP's handler that goes back with RTE keeps the status register it found in a variable, which
    is what it changes at (A7) and what RTE writes back;
  - an interrupt handler that saves the registers in fixed memory (movem.l Dn-An, abs) and puts them back before
    it returns gives the interrupted code its registers back: the C has them in its own variables, so those
    two moves are left out, where the save is the handler's first instruction or the profile's INTERRUPT_SAVES names
    it (the runtime keeps the globals the registers' values are in around the handler); a stretch the profile's
    INTERRUPT_STACK_SWITCH names, where the handler moves its return frame to the user's stack, is left out too (the
    C has no stack), and RTE and RTR are returns;
  - the profile's FRAME_WAIT, where the main loop finds nothing to do, waits for the next frame before its
    instruction (Effect frame_wait) and takes the interrupts after it (take_interrupts), as the scaffold does;
    so does each of its OTHER_FRAME_WAITS (Effect frame_wait ADDRESS);
    after an instruction that writes the status register, the interrupts it lets through are taken too.
The status register's mode bit swaps the stack pointers on the 68000: the C has one stack (the decompiler's
slots), so a write of the status register is the interrupt mask and the flags (write_sr), and USP is never read
but in the stretch left out.
"""
import contextlib
import copy
import dataclasses
import time

from decompiler.function import Block, Function
from v60 import ir

import game_profile
import recompile

from . import analysis
from . import analysis_cache
from . import disassembler as dis
from . import lift

VECTORS = range(1, 48)
INTERRUPT_VECTORS = range(24, 32)    # the spurious interrupt's and the autovectors
FRAME_WAIT = getattr(game_profile, "FRAME_WAIT", None)
# the profile's OTHER_FRAME_WAITS, none by default: where else than in its main loop the program waits for what only a
# frame changes (Sunset Riders' 00170E, the test switch its boot waits to be let go): {the instruction that reads it:
# its name in the C, from the board's frame.h}, frame_wait_at(NAME). They are not the branches of loops that spin a
# tuple in FRAME_WAIT gives the scaffold (m68000/translate.py)
OTHER_FRAME_WAITS = dict(getattr(game_profile, "OTHER_FRAME_WAITS", {}))
# where the interrupt handler moves its return frame to the user's stack ("move USP, A6" ... "move A6, USP"):
# (first, past the last) instruction left out
INTERRUPT_STACK_SWITCH = getattr(game_profile, "INTERRUPT_STACK_SWITCH", None)
# the profile's INTERRUPT_SAVES, none by default: the saves of the interrupted code's registers in fixed memory that
# are not their handler's first instruction (Sunset Riders' 001F42 "movem.l D0-D7/A0-A6, $104700.l", which 001FA4 takes
# back, after a part of the handler that keeps them on the stack), left out with the moves that take them back, as the
# ones a handler starts with are. One that is not safe to leave out stops the decompiler (Builder.later_save)
INTERRUPT_SAVES = tuple(getattr(game_profile, "INTERRUPT_SAVES", ()))
# the code the program runs in supervisor mode only (the reset's, the interrupt handlers'): (first, past the last)
# stretches where a privileged instruction needs no check of the mode
SUPERVISOR_CODE = getattr(game_profile, "SUPERVISOR_CODE", ())
REPLACED_CODE = getattr(game_profile, "REPLACED_CODE", {})
# the devices that do something when read (TMNT's K051960 in its ROM readback mode): a read there stays, its value
# used or not
EFFECT_READ_AREAS = list(getattr(game_profile, "EFFECT_READ_AREAS", ()))
# the profile's ASSEMBLY_STACKS, off by default, for a program written by hand (no compiler's frames nor stack
# arguments: not the memory-stack branch's MEMORY_STACK, which is for those): a function whose stack the slots
# cannot follow keeps it in memory
# (decompiler/stack.py) instead of stopping at a lost_stack() there; a routine that pops its own return address
# and goes back through the register it popped it into returns (Sunset Riders' 008B5A, which hands its digits back
# on the stack)
ASSEMBLY_STACKS = getattr(game_profile, "ASSEMBLY_STACKS", False)
# the profile's SIGNED_CODE_TABLES, off by default: a jump or call through a table of code whose base, the address the
# code loads, is inside a table symbols.txt describes (record=4 code=0) past its first entry goes to any of that
# table's entries, the ones before the base too, which a negative index reads (Sunset Riders' 023620 "lea $2363c.l,
# A6", 023626 "movea.l (A6,D7.w), A6" with four of the eight entries of 02362C before 02363C). Without it only the
# entries from the base on are known, and the C does nothing for the others. The C's switch of such a jump is on the
# address read, not on the index (decompiler/emit.py, SIGNED_TABLES)
SIGNED_CODE_TABLES = getattr(game_profile, "SIGNED_CODE_TABLES", False)
# the profile's UNKNOWN_JUMPS_STOP, off by default: a "jmp (An)" the analysis finds no target of, in code a path of
# its function reaches (Sunset Riders' 0199FE and 019A50, code nothing calls: the register is whatever their caller
# left there), stops the program at invalid_jump() of the register's value, as a jump through a table past its
# entries does. Without it the C writer refuses the function (structure.py: "block end ComputedJump")
UNKNOWN_JUMPS_STOP = getattr(game_profile, "UNKNOWN_JUMPS_STOP", False)
# the profile's NO_CODE_STOPS, off by default: a way that goes on into bytes that are no instruction (what an error's
# check falls into: Galaxy Force 2's 002494 "dbra" runs into the 4848 of a breakpoint at 002498, which no 68000 has)
# stops the program at invalid_jump() of that place. Without it such a way stops the decompiler
NO_CODE_STOPS = getattr(game_profile, "NO_CODE_STOPS", False)
# the profile's BREAKPOINTS, off by default: a stop at a place that holds 4848 (a breakpoint, which a 68000 takes as an
# illegal instruction) is the authors' own check of an error, and the C says breakpoint(), not invalid_jump() of the place
BREAKPOINTS = getattr(game_profile, "BREAKPOINTS", False)
BREAKPOINT = b"\x48\x48"
# the profile's HALF_READS, off by default: a value read from memory whose low half the next instruction writes over ("move.l
# (A2), D5; move.w ($200,A2), D5") reads as its high half alone, the only one anything sees. Not where a device that does
# something when read may be (effect_reads)
HALF_READS = getattr(game_profile, "HALF_READS", False)
# the profile's HANDLER_CALLS, none by default: a call or jump through a field of a structure ("movea.l ($1e,A5), A0",
# "jsr (A0)") or, with HANDLER_VARIABLES, through a variable goes to any of the code the program stores there: the
# addresses the analysis saw stored, and the code of the tables symbols.txt describes that HANDLER_CALLS says the program
# copies from, {the field's offset or the variable's address: (table, ...)} (Galaxy Force 2's objects keep the routine
# that runs them at +1E). With an instruction's address for the key, that jump goes to its tables' code ("adda.w (A0),
# A0", "jmp (A0)", from a table of distances). A function in place of a table is given the program's image and says the
# code that data only the game knows how to read names, as CODE_IN_DATA (m68000/analysis.py)
HANDLER_CALLS = getattr(game_profile, "HANDLER_CALLS", None)
# the profile's SLOT_SWITCHES, off by default: a jump into slots of code ("jmp (2,PC,Dn.w)", which the analysis follows with
# JUMP_SLOTS) is a switch of the function it is in, its slots places of that function; and an address of the program the
# code pushes to come back to ("pea back(pc)", then a jump into slots or to a routine) is where the C goes on: the way
# on to a routine is a call of it, and an rts a jump to the place (PushedReturns). Without it the slots are functions,
# and the jump one to code nothing knows
SLOT_SWITCHES = getattr(game_profile, "SLOT_SWITCHES", False)
# the profile's PUSHED_CONSTANTS, none by default: {an instruction: what it reads}, where that is a number the function has
# just pushed for it, read through another register than the stack's (an ABCD, which only adds from memory)
PUSHED_CONSTANTS = dict(getattr(game_profile, "PUSHED_CONSTANTS", {}))
# the profile's INTERRUPT_RETURNS, none by default: where an interrupt's handler writes over the address it will go back to,
# {the instruction: the function the program goes on in, from its start, instead of where it was}
INTERRUPT_RETURNS = dict(getattr(game_profile, "INTERRUPT_RETURNS", {}))
# the profile's STACK_RESTARTS, none by default: functions that begin with the stack anew, or that code deep in calls jumps
# to, for good. A jump to one is start_over(function): what was running is left, and the program goes on there. (Code that
# runs into one calls it as its last thing, as any other)
STACK_RESTARTS = frozenset(getattr(game_profile, "STACK_RESTARTS", ()))
# the profile's RETURN_WRITES, none by default: where a function writes one of those over the address it goes back to,
# {the instruction: the function}: its return is that start_over(), and a variable remembers it up to there
RETURN_WRITES = dict(getattr(game_profile, "RETURN_WRITES", {}))
# the profile's SLOTS_PAST, none by default: the places an index past every slot goes to, in the middle of the code that
# follows them, {the first slot: (each place, 4 bytes on from the one before)}; each one a function (a func line)
SLOTS_PAST = getattr(game_profile, "SLOTS_PAST", {})
# the profile's STACK_ARGUMENTS, none by default: the bytes a function reads of what its caller has on the stack, {the
# function: {a name for each: (where it is, in bytes over SP at the call; the instructions that read it)}}: parameters of
# those names, in registers the processor has not
STACK_ARGUMENTS = getattr(game_profile, "STACK_ARGUMENTS", {})
STACK_ARGUMENT_REGISTERS = {name: 240 + number for number, name in enumerate(
    sorted({name for names in STACK_ARGUMENTS.values() for name in names}))}
STACK_ARGUMENT_READS = {address: STACK_ARGUMENT_REGISTERS[name] for names in STACK_ARGUMENTS.values()
                        for name, (_, reads) in names.items() for address in reads}
RETURN_WRITTEN = -0x200     # (that variable's place: "local FUNCTION INSTRUCTION s200 NAME")
# the profile's CASE_LOOPS, none by default: the loops that jump into slots for each thing they go over, whose cases jump
# back to the loop's last step and to one another's code, {the step's address: (the function the loop is in, the variable
# the loop keeps the copy of on the stack that its cases read as "(A7)", or None)}. Each case (a func line of the
# symbols) is a function that returns where it jumps to the step, and the loop calls it
CASE_LOOPS = getattr(game_profile, "CASE_LOOPS", {})
# the profile's INNER_ROUTINES, none by default: the pieces of a function that several of its ways go through on the way to
# one place, {the function's address: {the piece's: the address it always goes on to}}. Each piece (a func line of the
# symbols) is a function of its own, which the ways call: it returns where the code goes on to that place
INNER_ROUTINES = getattr(game_profile, "INNER_ROUTINES", {})
CASE_LOOPS = {**CASE_LOOPS, **{place: (owner, None) for owner, pieces in INNER_ROUTINES.items() for place in pieces.values()}}
# the profile's LINK_JUMPS_RETURN, no register by default: a "jmp (An)" of one of those registers that the analysis finds
# no target of, in a function that never writes the register, is the function's return: the register holds the address
# its caller left to go back to ("lea back(pc),A6; bra routine", the routines of the EEPROM, the sound editor's text
# routines: Sunset Riders' 0199FE and 019A50, which nothing calls, and so have no caller to say where). It is a return,
# the function takes no such register, and it is not UNKNOWN_JUMPS_STOP's invalid_jump(). A register the function does
# write is not a link register: its jump stays as it was
LINK_JUMPS_RETURN = frozenset(getattr(game_profile, "LINK_JUMPS_RETURN", ()))
# the profile's TRAP_STATUS, off by default: a TRAP whose handler goes back with RTE is a call that leaves the status
# register as the handler leaves the one the exception pushed (Sunset Riders' TRAP #0 and #1, 001E90 "ori.w #$600, (A7)"
# and 001E9A "andi.w #$f8ff, (A7)": the interrupt mask of the code that takes them). The handler starts by keeping
# read_status(), and RTE is write_status() of it, then the interrupts it lets through: no return_from_exception(),
# which is for the interrupts' handlers (the runtime runs those, and keeps what they interrupted). A handler that never
# goes back with RTE stays as it is (TRAP #2 and #3, 001EA4 and 001EBC). Without it what the handler does to (A7) is
# lost: the C has no exception's frame
TRAP_STATUS = getattr(game_profile, "TRAP_STATUS", False)
MEMORY_MODES = ("indirect", "disp", "index", "postinc", "predec")
SHIFTS = ("asl", "asr", "lsl", "lsr")


def high_half(node):
    """A load as its high half alone (HALF_READS), or None"""
    if not isinstance(node, ir.Load):
        return None
    half = node.bits // 2
    return ir.op("shl", (ir.zext(ir.Load(node.address, half), node.bits), ir.const(half, 8)), node.bits)


def key(address):
    return address & 0xFFFFFF


def waits_for_frame(address):
    return address == FRAME_WAIT or address in OTHER_FRAME_WAITS


class Found(analysis.Analysis):
    """The static analysis, keeping what each jump or call through a register can reach"""

    def reset(self):
        super().reset()
        self.computed_targets = set()
        self.computed_values = {}       # {address of the jump or call: what the register can hold}
        self.in_computed = False
        self.pushed = None              # (how many instructions, what their peas push) (pushed_places)
        self.handler_calls = {}         # {address of the jump or call: the field's offset or the variable's address}
        self.effect_reads = set()       # instructions that may read a device that does something when read

    def note_store(self, instruction, state):
        super().note_store(instruction, state)
        if not EFFECT_READ_AREAS:
            return
        # a read through an address register that can hold a place in a device that does something when read
        for operand in instruction.operands[:1] if instruction.mnemonic not in ("cmpm", "addx", "subx", "abcd", "sbcd")                 else instruction.operands:
            if operand.mode in MEMORY_MODES and any(
                    kind in (analysis.CONSTANT, analysis.CURSOR) and any(start <= value < end for start, end in EFFECT_READ_AREAS)
                    for kind, value in analysis.known(state.get(operand.reg))):
                self.effect_reads.add(instruction.address)

    def computed(self, instruction, state, block):
        operand = instruction.operands[0]
        values = state.get(operand.reg) if operand.mode in ("indirect", "disp") else None
        found = self.computed_values.setdefault(instruction.address, set())
        found.update(analysis.known(values))
        if HANDLER_CALLS is not None and operand.mode == "indirect" and not found:
            for previous in reversed(block[:-1]):
                if operand.reg in analysis.writes(previous):
                    source = previous.operands[0]
                    if previous.mnemonic == "movea" and source.mode == "disp":
                        self.handler_calls[instruction.address] = source.disp
                    elif previous.mnemonic == "movea" and source.mode in ("abs_short", "abs_long"):
                        self.handler_calls[instruction.address] = key(source.value)
                    break
        self.in_computed = True
        self.slot_jump = operand.mode == "pc_index" and instruction.flow == dis.FLOW_JUMP
        try:
            super().computed(instruction, state, block)
        finally:
            self.in_computed = False

    def slots_of(self, instruction):
        """The places a jump or call into slots of code goes to"""
        operand = instruction.operands[0]
        if operand.mode != "pc_index":
            return []
        first = key(operand.base + operand.disp)
        if first in self.masked_slots:
            return self.masked_places[first]
        count, length = self.slot_tables.get(first, (0, 0))
        places = [first + length * index for index in range(count)]
        after = first + length * count
        # (not what follows the slots where a pea pushes it, for them to come back to: an index past them would run it with
        # its own address still on the stack, and again when it returns; nor a routine the program calls)
        past = [place for place in SLOTS_PAST.get(first, ()) if self.symbols.get(place) is not None]
        return places + [after] + past if after in self.after_slots and after not in self.pushed_places() | self.functions \
            or after in self.after_slots and self.symbols.get(after) is not None and CASE_LOOPS else places

    def pushed_places(self):
        """The places the program's "pea place(pc)" push"""
        if self.pushed is None or self.pushed[0] != len(self.instructions):
            self.pushed = len(self.instructions), {
                key(instruction.operands[0].value) for instruction in self.instructions.values()
                if instruction.mnemonic == "pea" and instruction.operands[0].mode == "pc_disp"}
        return self.pushed[1]

    def enter(self, address, state=None, kind=None):
        if self.in_computed and not (SLOT_SWITCHES and self.slot_jump):
            self.computed_targets.add(address & 0xFFFFFF)
        super().enter(address, state, kind)

    def around(self, base):
        """The entries of the table of code symbols.txt describes that 'base' is inside of, past its first entry
        (SIGNED_CODE_TABLES), or ()"""
        if not SIGNED_CODE_TABLES:
            return ()
        for start, symbol in self.symbols.items():
            layout = symbol.layout if symbol.kind == "data" else None
            if layout is None or layout.count is None or layout.record != 4 or list(layout.code) != [(0, None)]:
                continue
            if start < base < start + 4 * layout.count and (base - start) % 4 == 0:
                return tuple(self.mem.r32(start + 4 * index) & 0xFFFFFF for index in range(layout.count))
        return ()

    def signed_tables(self):
        """The bases of the tables of code a negative index reads too (around())"""
        return frozenset(value for values in self.computed_values.values() for kind, value in values
                         if kind == analysis.ENTRY and self.around(value))

    def targets(self, address):
        """The code a jump or call through a register at 'address' can reach (sorted), from what the register can
        hold: addresses, entries of tables of code, entries of tables of tables, fields of tables of records"""
        instruction = self.instructions[address]
        operand = instruction.operands[0]
        offset = operand.disp if operand.mode == "disp" else 0
        found = set(self.slots_of(instruction)) if SLOT_SWITCHES else set()
        for kind, value in self.computed_values.get(address, ()):
            if kind == analysis.CONSTANT:
                if key(value + offset) in self.instructions:
                    found.add(key(value + offset))
            elif kind == analysis.ENTRY and offset == 0:
                found.update(self.code_tables.get(value, ()))
                found.update(self.around(value))
            elif kind == analysis.ENTRY2 and offset == 0:
                for table in self.table_tables.get(value, ()):
                    found.update(self.code_tables.get(table, ()))
            elif kind == analysis.FIELD and offset == 0:
                found.update(self.field_tables.get(value, ()))
        if HANDLER_CALLS is not None:
            place = self.handler_calls.get(address)
            if place is not None:
                found.update(self.stores.get(place, ()))
                found.update(self.variable_stores.get(place, ()))
            tables = set(HANDLER_CALLS.get(place, ())) | set(HANDLER_CALLS.get(address, ()))
            found.update(entry for (table, _), entries in self.field_tables.items() if table in tables for entry in entries)
            found.update(entry for table in tables for entry in self.offset_tables.get(table, ()))
            # (a table of records is read as one of code when symbols.txt describes it, m68000/analysis.py's walk_all)
            found.update(entry for table in tables if not callable(table) for entry in self.code_tables.get(table, ()))
            found.update(entry for table in tables if callable(table) for entry in table(self.image))
        return sorted(target for target in found if target in self.instructions)


class Program(recompile.Program):
    """The analysed 68000 program, split into functions for the decompiler"""

    def __init__(self, image, symbols):
        # (the analysis is kept between runs, m68000/analysis_cache.py: what it holds after the walk is loaded when
        # the program, the symbols, the profile and the code that analyses are what they were)
        state = analysis_cache.load(self, image, symbols)
        if state is not None:
            vars(self).update(state)
            self.name_entries()
            return
        started = time.time()
        with analysis_cache.Recording() if analysis_cache.mode() != "off" else contextlib.nullcontext() as recording:
            self.analyse(image, symbols)
        if recording is not None:
            vars(self).update(analysis_cache.store(self, image, symbols, recording, time.time() - started))
            self.name_entries()

    def analyse(self, image, symbols):
        self.image = image
        self.mem = dis.FlatMemory(image)
        self.symbols = symbols
        self.analysis = Found(image, symbols)
        self.analysis.run()
        # (what the decompiler's data flow asks of the V60's analysis: no stores of code addresses into slots
        # it follows, no tables of calls; the 68000's calls through registers carry their choices)
        self.analysis.pointer_writes = []
        self.analysis.table_writes = []
        self.analysis.pointer_tables = {}
        self.analysis.table_targets = {}
        instructions = self.analysis.instructions
        for wait in OTHER_FRAME_WAITS:
            if wait not in instructions or instructions[wait].flow not in (dis.FLOW_NORMAL, dis.FLOW_JUMP):
                raise SystemExit(f"game_profile.py: OTHER_FRAME_WAITS {wait:06X} is no instruction of the program that "
                                 "goes on to one place")
        self.handlers = [key(self.mem.r32(4 * vector)) for vector in VECTORS]
        self.find_register_returns()

        entries = set(self.analysis.functions) | self.analysis.computed_targets
        entries.update(self.handlers)
        for table in self.analysis.code_tables.values():
            entries.update(table)
        for table in self.analysis.field_tables.values():
            entries.update(table)
        entries.update(address for address, symbol in symbols.items() if symbol.kind in ("func", "code"))
        entries -= set(self.return_points)
        entries |= set(self.register_routines)
        self.entries = {address for address in entries if address in instructions}

        self.find_cases()
        self.bodies = {entry: self.walk(entry) for entry in sorted(self.entries)}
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
        # (the cases, and what they share: {function: the variable on the stack})
        self.case_parts = {}
        work = [(entry, kept) for entry, (_, kept) in self.cases.items()]
        while work:
            entry, kept = work.pop()
            if entry in self.case_parts:
                continue
            self.case_parts[entry] = kept
            work += [(successor, kept) for instruction in self.bodies[entry].values()
                     for successor in self.successors(instruction)
                     if successor in self.entries and successor not in CASE_LOOPS]
        self.name_entries()
        self.second_entries = {}
        self.inner_entries = {}

    def find_cases(self):
        """self.case_steps: {the function a loop is in: the steps of its loops}; self.cases: {a case's address: (the step
        it goes back to, the variable on the stack)} (CASE_LOOPS)"""
        self.case_steps, self.cases = {}, {}
        for step, (owner, kept) in CASE_LOOPS.items():
            if step not in self.analysis.instructions or owner not in self.entries:
                raise SystemExit(f"game_profile.py: CASE_LOOPS {step:06X}: no code there, or no function at {owner:06X}")
            self.case_steps.setdefault(owner, []).append(step)
            for instruction in super().walk(owner).values():
                if instruction.flow != dis.FLOW_JUMP or instruction.target is not None:
                    continue
                for slot in self.analysis.slots_of(instruction):
                    # (the slot's jump, or the code after the last one)
                    place = self.analysis.instructions[slot]
                    target = slot if slot in self.entries else key(place.target) if place.target is not None else None
                    if target in self.entries and target != owner and self.reaches(target, step):
                        self.cases[target] = step, kept
        for owner, pieces in INNER_ROUTINES.items():
            for piece, place in pieces.items():
                if piece not in self.entries or not self.reaches(piece, place):
                    raise SystemExit(f"game_profile.py: INNER_ROUTINES {piece:06X}: no func line, or it never gets to {place:06X}")
                self.cases[piece] = place, None

    def reaches(self, entry, step):
        """True if the code at 'entry' goes on to 'step' in the end, through other functions too"""
        seen, work = set(), [entry]
        while work:
            address = work.pop()
            if address == step:
                return True
            if address in STACK_RESTARTS:
                continue    # (that is no case's way back to its loop)
            if address not in seen:
                seen.add(address)
                work += self.successors(self.analysis.instructions[address])
        return False

    def walk(self, entry):
        """The instructions of the function at 'entry': a loop's case ends where it jumps to the loop's step"""
        if not CASE_LOOPS:
            return super().walk(entry)
        body, stack = {}, [entry, *self.case_steps.get(entry, ())]
        while stack:
            address = stack.pop()
            if address in body or address != entry and address in self.entries \
                    or address in CASE_LOOPS and address not in self.case_steps.get(entry, ()):
                continue
            body[address] = self.analysis.instructions[address]
            stack += self.successors(body[address])
        return body

    def name_entries(self):
        """What the symbols' names say of the functions: their names, and which are the "unreached_" ones (the only
        thing of a name the analysis' cache does not keep: analysis_cache.py)"""
        self.names = self.choose_names()
        self.unreached = {address for address, symbol in self.symbols.items()
                          if symbol.kind == "func" and symbol.name.startswith("unreached_") and address in self.entries}

    def find_register_returns(self):
        """The routines that return through a register, and the calls of them: "lea back, An" then, a few
        instructions on that leave An alone, "bra routine" (or jmp), where the routine ends with "jmp (An)" to
        back. self.register_calls: {address of the bra: (routine, back, register)}; self.return_points: the
        backs; self.register_routines: {routine: register}; self.register_returns: the jmp (An)."""
        instructions = self.analysis.instructions
        self.register_calls = {}
        self.register_routines = {}
        self.register_returns = set()
        self.return_points = set()
        backs = {}
        for address, instruction in instructions.items():
            if instruction.mnemonic != "jmp" or instruction.target is not None \
                    or instruction.operands[0].mode != "indirect":
                continue
            values = self.analysis.computed_values.get(address, ())
            constants = {key(value) for kind, value in values if kind == analysis.CONSTANT}
            if not constants or not constants <= set(instructions):
                continue
            backs[address] = (instruction.operands[0].reg, constants)
        wanted = {}
        for jump, (register, constants) in backs.items():
            for back in constants:
                wanted.setdefault((back, register), []).append(jump)
        for address, instruction in instructions.items():
            if instruction.mnemonic not in ("lea", "movea") or len(instruction.operands) != 2:
                continue
            source, destination = instruction.operands
            if destination.mode != "areg" or source.mode not in ("abs_short", "abs_long", "pc_disp", "immediate"):
                continue
            back = key(source.value)
            jumps = wanted.get((back, destination.reg))
            if not jumps:
                continue
            # on to the jump into the routine, past instructions that leave the register alone
            where = address + instruction.length
            for _ in range(4):
                following = instructions.get(where)
                if following is None:
                    break
                if following.mnemonic in ("bra", "jmp") and following.target is not None:
                    routine = key(following.target)
                    self.register_calls[where] = (routine, back, destination.reg)
                    self.register_routines[routine] = destination.reg
                    self.return_points.add(back)
                    break
                if following.flow != dis.FLOW_NORMAL or destination.reg in analysis.writes(following):
                    break
                where += following.length
        for jump, (register, constants) in backs.items():
            if constants <= self.return_points:
                self.register_returns.add(jump)

    def successors(self, instruction):
        """Addresses execution can go on at inside the same function"""
        flow = instruction.flow
        address = instruction.address
        if address in self.register_calls:
            return [self.register_calls[address][1]]
        if address in self.register_returns:
            return []
        following = []
        if flow in (dis.FLOW_NORMAL, dis.FLOW_BRANCH, dis.FLOW_CALL):
            following.append(key(address + instruction.length))
        if flow in (dis.FLOW_BRANCH, dis.FLOW_JUMP) and instruction.target is not None:
            following.append(key(instruction.target))
        if SLOT_SWITCHES:
            if flow == dis.FLOW_JUMP and instruction.target is None:
                following += self.analysis.slots_of(instruction)
            elif self.pushed_return(instruction) is not None:
                following.append(self.pushed_return(instruction))
        if NO_CODE_STOPS:
            following = [address for address in following if address in self.analysis.instructions]
        return following

    def stop(self, target):
        """What the C does where the code goes to 'target', which is no code the analysis knows"""
        if BREAKPOINTS and isinstance(target, ir.Const) and \
                bytes(self.image[key(target.value):key(target.value) + 2]) == BREAKPOINT:
            return ir.Effect("breakpoint", ())
        return ir.Effect("invalid_jump", (target,))

    def pushed_return(self, instruction):
        """The place of the program "pea back(pc)" pushes for an rts to go to, or None"""
        if instruction.mnemonic != "pea" or instruction.operands[0].mode not in ("pc_disp", "abs_long", "abs_short"):
            return None
        place = key(instruction.operands[0].value)
        return place if place in self.analysis.instructions else None

    def choose_names(self):
        named = {address: symbol.name for address, symbol in self.symbols.items() if symbol.kind in ("func", "code")}
        return {entry: named.get(entry, f"func_{entry:06X}") for entry in sorted(self.entries)}    # (sorted: in any run)


LINK_SAVES = -0x7F000000    # (frame_statements' slots: far from any the stack's own offsets give)


def pushes_long(instruction):
    """Whether the instruction is a MOVE of a long to the stack ("move.l A5, -(A7)")"""
    if instruction.mnemonic != "move" or instruction.size != "l":
        return False
    destination = instruction.operands[1]
    return destination.mode == "predec" and destination.reg == "A7"


class LongPush(lift.Lifter):
    """Lifts a MOVE of a long to the stack, which writes it whole: the decompiler's slots are as wide as what is
    pushed, and what takes it back reads a long ("movea.l (A7)+, A5"). The bus's order of its halves (lift.py's,
    the low one first) does not matter to the stack, as with MOVEM's (stack_movem)"""

    def write_long_low_first(self, address, value):
        self.emit(ir.Store(address, value, 32))


def named_registers(instruction):
    """The registers an instruction's operands name"""
    return {name for operand in instruction.operands
            for name in (operand.reg, operand.index, *operand.registers) if name}


def runs_code(instruction):
    """Whether an instruction may run other code and come back: a call, or an exception's handler"""
    return instruction.flow == dis.FLOW_CALL or instruction.mnemonic in ("trap", "trapv", "chk", "divu", "divs")


def registers_kept(instruction, intact, pushed):
    """(the registers that hold what they did where the code started, what MOVEM has pushed, the last one last:
    (its registers, those 'intact' then), None where it is not followed) after 'instruction', from before it. A
    register an instruction names may be changed, and any register by a call, which leaves the stack as it was"""
    operands = instruction.operands
    if instruction.mnemonic == "movem" and instruction.size == "l":
        first, second = operands
        if first.mode == "reglist" and second.mode == "predec" and second.reg == "A7":
            return intact, None if pushed is None else pushed + ((first.registers, intact),)
        if second.mode == "reglist" and first.mode == "postinc" and first.reg == "A7":
            listed = frozenset(second.registers)
            if pushed and pushed[-1][0] == second.registers:
                return intact - listed | listed & pushed[-1][1], pushed[:-1]
            return intact - listed, None
    if runs_code(instruction):
        return frozenset(), pushed
    named = named_registers(instruction)
    if "A7" in named or instruction.mnemonic in ("link", "unlk", "pea") \
            or any(operand.mode == "sr" for operand in operands):
        pushed = None
    return intact - named, pushed


def frame_statements(instruction):
    """LINK and UNLK with ASSEMBLY_STACKS: the frame in memory as the 68000 makes it (SP down by the register's 4
    bytes, the register at SP, SP down by the frame's size; and back), but the register LINK saves kept in a slot of
    its own for UNLK to put back (LINK_SAVES + 4 times the register), not in the memory the stack is in, which nothing
    else reads: with its stack in memory a function would otherwise read the register to store it there and hand it on
    to every caller as something it takes (008B5A's A3, which the data flow found carried from a routine to the next)"""
    sp = ir.Reg(lift.SP, 32)

    def moved(amount):
        return ir.SetReg(lift.SP, ir.op("add", (sp, ir.const(amount & 0xFFFFFFFF, 32)), 32))
    if instruction.mnemonic == "link":
        areg, displacement = instruction.operands
        index = lift.register(areg.reg)
        return [ir.SetStack(LINK_SAVES + 4 * index, ir.Reg(index, 32), 32), moved(-4), ir.SetReg(index, sp),
                moved(displacement.value)]
    index = lift.register(instruction.operands[0].reg)
    return [ir.SetReg(lift.SP, ir.Reg(index, 32)), ir.SetReg(index, ir.Stack(LINK_SAVES + 4 * index, 32)), moved(4)]


def moved_stack(amount):
    """SP up by 'amount' bytes"""
    return ir.SetReg(lift.SP, ir.op("add", (ir.Reg(lift.SP), lift.const(amount & 0xFFFFFFFF)), 32))


def keep_status(first):
    """What the exception does as a TRAP's handler starts (TRAP_STATUS): the status register pushed (on top of the
    address the call stands for), and, unless the handler's 'first' instruction sets it whole, the supervisor's mode"""
    pushed = ir.Load(ir.Reg(lift.SP), 16)
    statements = [moved_stack(-2), ir.Store(ir.Reg(lift.SP), ir.op("helper:read_status", (), 16), 16)]
    if first.mnemonic != "move" or first.operands[1].mode != "sr":
        statements.append(ir.Effect("write_sr", (ir.op("or", (pushed, lift.const(lift.SR_S, 16)), 16),)))
    return statements


def put_back_status():
    """RTE in such a handler: the status register it pulls, and the interrupts that lets through"""
    return [ir.Effect("write_sr", (ir.Load(ir.Reg(lift.SP), 16),)), moved_stack(2), ir.Effect("take_interrupts", ())]


def stack_change(instruction):
    """How many bytes an instruction that goes on to the next one moves A7 by, or None where it is not known"""
    size = {"b": 2, "w": 2, "l": 4}.get(instruction.size, 0)
    if instruction.mnemonic == "pea":
        return -4
    if instruction.mnemonic == "movem":
        first, second = instruction.operands
        if first.mode == "reglist":
            return -size * len(first.registers) if second.mode == "predec" and second.reg == "A7" else 0
        return size * len(second.registers) if first.mode == "postinc" and first.reg == "A7" else 0
    change = 0
    for operand in instruction.operands:
        if operand.mode == "predec" and operand.reg == "A7":
            change -= size
        elif operand.mode == "postinc" and operand.reg == "A7":
            change += size
    last = instruction.operands[-1] if instruction.operands else None
    if last is not None and last.mode == "areg" and last.reg == "A7":
        first = instruction.operands[0]
        if instruction.mnemonic in ("addq", "adda", "addi", "subq", "suba", "subi") and first.mode in ("immediate", "quick"):
            return first.value if instruction.mnemonic.startswith("add") else -first.value
        if instruction.mnemonic == "lea" and first.mode == "disp" and first.reg == "A7":
            return first.disp
        return None
    return None if instruction.mnemonic in ("link", "unlk") else change


class PushedReturns:
    """The places a function pushes to come back to (SLOT_SWITCHES), as the ways its C goes: each block is copied for what
    the stack holds there of such places, the instruction that pushes one is left out, a return with one on top goes on
    at it, and a jump to another routine is a call that comes back to it"""

    def __init__(self, builder, function):
        self.builder = builder
        self.program = builder.program
        self.function = function
        self.made = {}
        self.dropped = set()        # the peas whose place is used in another way: they stay as they are

    def run(self):
        peas = {address for block in self.function.blocks.values() for address in block.addresses
                if self.program.pushed_return(self.program.bodies[self.function.entry][address]) is not None}
        while peas - self.dropped:
            self.made = {}
            wrong = self.follow()
            if wrong is None:
                self.function.blocks = self.made
                return
            self.dropped |= wrong

    def label_of(self, label, stack):
        """The block at 'label' with 'stack' on it: ((the pea, the bytes pushed after it), ...)"""
        return label if not stack else ("pushed", label, stack)

    def follow(self):
        """Every way from the function's start. None, or the peas something else than a return uses"""
        body = self.program.bodies[self.function.entry]
        work, seen = [(self.function.entry, ())], set()
        while work:
            label, stack = work.pop()
            if (label, stack) in seen:
                continue
            seen.add((label, stack))
            old = self.function.blocks[label]
            block = Block(self.label_of(label, stack), addresses=list(old.addresses))
            left_out = set()
            for address in old.addresses:
                instruction = body[address]
                if instruction.flow not in (dis.FLOW_NORMAL, dis.FLOW_CALL):
                    continue
                back = self.program.pushed_return(instruction)
                if back is not None and address not in self.dropped:
                    if len(stack) == 8:
                        return {address}
                    stack += ((address, 0),)
                    left_out.add(address)
                    continue
                if not stack:
                    continue
                pea, held = stack[-1]
                change = stack_change(instruction) if instruction.flow == dis.FLOW_NORMAL else 0
                reads = max((operand.disp if operand.mode == "disp" else 0) + 1 if operand.mode in ("disp", "indirect")
                            else 1000 if operand.mode == "index" else -1 for operand in instruction.operands
                            if operand.reg == "A7") if any(operand.reg == "A7" and operand.mode in (
                                "disp", "indirect", "index") for operand in instruction.operands) else 0
                if held == 0 and change == 4 and instruction.mnemonic in ("addq", "adda", "addi", "lea"):
                    stack = stack[:-1]      # (the way that does not go back: the place taken off the stack)
                    left_out.add(address)
                    continue
                if change is None or held - change < 0 or reads > held or any(
                        operand.mode == "areg" and operand.reg == "A7" for operand in instruction.operands[:-1]):
                    return {entry[0] for entry in stack}
                stack = stack[:-1] + ((pea, held - change),)
            block.statements = [statement for statement in copy.deepcopy(old.statements)
                                if getattr(statement, "origin", None) not in left_out]
            end = copy.deepcopy(old.end)

            def way(target):
                """The label of the way on to 'target' from here"""
                if stack and target == self.function.entry:
                    return self.called(target, stack, work, getattr(end, "origin", None))
                if stack and isinstance(target, tuple) and target[0] == "tail":
                    return self.called(target[1], stack, work, getattr(end, "origin", None))
                work.append((target, stack))
                return self.label_of(target, stack)

            if stack and isinstance(end, (ir.Return, ir.TailCall)):
                pea, held = stack[-1]
                if held:
                    return {entry[0] for entry in stack}
                if isinstance(end, ir.TailCall):
                    call = ir.Call(target=end.target, return_address=self.back(pea))
                    call.origin = getattr(end, "origin", None)
                    block.statements.append(call)
                origin = getattr(end, "origin", None)
                end = ir.Goto(self.place(pea, stack[:-1], work, origin))
                end.origin = origin
            elif isinstance(end, ir.Goto):
                end.target = way(end.target)
            elif isinstance(end, ir.Branch):
                end.target, end.otherwise = way(end.target), way(end.otherwise)
            elif isinstance(end, ir.Switch):
                end.cases = {case: way(target) for case, target in end.cases.items()}
            elif stack and isinstance(end, ir.ComputedJump):
                return {entry[0] for entry in stack}
            if any(entry is None for entry in (getattr(end, "target", 0), getattr(end, "otherwise", 0))) or isinstance(
                    end, ir.Switch) and None in end.cases.values():
                return {entry[0] for entry in stack}
            block.end = end
            self.made[block.label] = block
        return None

    def back(self, pea):
        return self.program.pushed_return(self.program.bodies[self.function.entry][pea])

    def place(self, pea, stack, work, origin):
        """The label of the place 'pea' pushed, with what is left on the stack"""
        back = self.back(pea)
        if back in self.function.blocks:
            work.append((back, stack))
            return self.label_of(back, stack)
        label = ("tail", back)      # (another function starts there)
        if label not in self.made and label not in self.function.blocks:
            self.function.blocks[label] = Block(label, end=ir.TailCall(back))
            self.function.blocks[label].end.origin = origin
        if stack:
            return self.called(back, stack, work, origin)
        work.append((label, ()))
        return label

    def called(self, target, stack, work, origin):
        """The label of a block that calls 'target' and goes on at the place on top of 'stack', or None"""
        pea, held = stack[-1]
        if held:
            return None
        label = ("called", target, stack)
        if label not in self.made:
            call = ir.Call(target=target, return_address=self.back(pea))
            block = self.made[label] = Block(label, statements=[call])
            block.end = ir.Goto(self.place(pea, stack[:-1], work, origin))
            call.origin = block.end.origin = origin
        return label


class Builder:
    """Lifts the functions of a Program"""

    def __init__(self, program):
        self.program = program
        self.analysis = program.analysis
        self.mem = program.mem
        self.entries = program.entries
        self.handlers = set(program.handlers)
        self.saved = self.saved_registers()
        self.status_handlers = self.find_status_handlers()

    def find_status_handlers(self):
        """The TRAPs' handlers that go back with RTE, with TRAP_STATUS. Not one that is an interrupt's too: the
        runtime runs it, not a call, and return_from_exception() puts back what it interrupted"""
        if not TRAP_STATUS:
            return set()
        traps = {self.program.handlers[VECTORS.index(lift.VECTOR_TRAP + number)] for number in range(16)}
        interrupts = {self.program.handlers[VECTORS.index(vector)] for vector in INTERRUPT_VECTORS}
        return {handler for handler in traps - interrupts
                if any(instruction.mnemonic == "rte" for instruction in self.program.bodies.get(handler, {}).values())}

    def saved_registers(self):
        """The interrupt handlers' moves of every register to fixed memory and back (movem.l regs, abs at the
        start; movem.l abs, regs before the return): {address of either move}"""
        found = set()
        for handler in self.handlers:
            body = self.program.bodies.get(handler)
            first = body.get(handler) if body else None
            if first is None or first.mnemonic != "movem" or first.operands[0].mode != "reglist" \
                    or first.operands[1].mode not in ("abs_short", "abs_long"):
                continue
            place = first.operands[1].value
            back = [address for address, instruction in body.items() if instruction.mnemonic == "movem"
                    and instruction.operands[0].mode in ("abs_short", "abs_long") and instruction.operands[0].value == place
                    and instruction.operands[1].registers == first.operands[0].registers]
            if back:
                found |= {handler, *back}
        for save in INTERRUPT_SAVES:
            found |= self.later_save(save)
        return found

    def later_save(self, save):
        """{'save' (INTERRUPT_SAVES), the moves that take back what it saves}. They are left out, so the registers stay
        what the handler leaves in them where it would have taken them back: each has to hold at the save what the
        interrupted code had, every way on from it has to take them back, and after that the handler may not use
        them. Anything else stops the decompiler"""
        def refuse(why):
            raise SystemExit(f"game_profile.py: INTERRUPT_SAVES {save:06X} {why}")

        bodies, successors = self.program.bodies, self.program.successors
        interrupts = {self.program.handlers[VECTORS.index(vector)] for vector in INTERRUPT_VECTORS}
        owners = [entry for entry, body in bodies.items() if save in body]
        if not owners or not set(owners) <= interrupts:
            refuse("is in no interrupt's handler, or in other code too")
        if len(owners) > 1:
            refuse("is in more than one interrupt's handler")
        handler = owners[0]
        body = bodies[handler]
        move = body[save]
        if move.mnemonic != "movem" or move.size != "l" or move.operands[0].mode != "reglist" \
                or move.operands[1].mode not in ("abs_short", "abs_long") or "A7" in move.operands[0].registers:
            refuse(f"({move.text}) is no MOVEM of registers, as longs and without A7, to a fixed address")
        listed, place = move.operands[0].registers, key(move.operands[1].value)
        back = {address for address, instruction in body.items()
                if instruction.mnemonic == "movem" and instruction.size == "l"
                and instruction.operands[0].mode in ("abs_short", "abs_long")
                and key(instruction.operands[0].value) == place and instruction.operands[1].registers == listed}
        if not back:
            refuse(f"({move.text}) has no MOVEM of its handler that takes the same registers back")
        if any(back & set(other) for entry, other in bodies.items() if entry != handler):
            refuse("is taken back in code another function has too")
        for address, instruction in self.analysis.instructions.items():
            if address not in back | {save} and instruction.mnemonic not in ("lea", "pea") and any(
                    operand.mode in ("abs_short", "abs_long") and 0 <= key(operand.value) - place < 4 * len(listed)
                    for operand in instruction.operands):
                refuse(f"keeps the registers where {address:06X} ({instruction.text}) reads or writes")

        # from the handler's start to the save
        states = {handler: (frozenset(listed), ())}
        work = [handler]
        while work:
            address = work.pop()
            if address == save:
                continue
            intact, pushed = registers_kept(body[address], *states[address])
            for successor in successors(body[address]):
                if successor not in body:
                    continue
                old = states.get(successor)
                new = (intact, pushed) if old is None \
                    else (old[0] & intact, old[1] if old[1] == pushed else None)
                if new != old:
                    states[successor] = new
                    work.append(successor)
        if save not in states:
            refuse("is where nothing from its handler's start leads")
        changed = set(listed) - states[save][0]
        if changed:
            refuse(f"saves {' '.join(sorted(changed))}, which the handler may have changed before it")
        if back & set(states):
            refuse(f"is taken back ({min(back & set(states)):06X}) on a way that does not save it")

        # from the save to where they are taken back, and from there on
        seen, work = set(), [(successor, False) for successor in successors(move)]
        work += [(successor, True) for address in back for successor in successors(body[address])]
        while work:
            address, taken = work.pop()
            if (address, taken) in seen or (address in back and not taken):
                continue
            seen.add((address, taken))
            instruction = body.get(address)
            if instruction is None:
                refuse(f"goes on at {address:06X}, in another function, "
                       + ("after" if taken else "before") + " the registers are taken back")
            following = successors(instruction)
            if taken and (runs_code(instruction) or named_registers(instruction) & set(listed)):
                refuse(f"has {address:06X} ({instruction.text}) use the registers, or run other code, after they are "
                       "taken back")
            if not taken and (address == save or not following):
                refuse(f"gets to {address:06X} ({instruction.text}) with the registers not taken back")
            if taken and instruction.flow != dis.FLOW_RETURN and not following:
                refuse(f"gets to {address:06X} ({instruction.text}), which goes nowhere known")
            work += [(successor, taken) for successor in following]
        return {save, *back}

    def build(self, entry):
        body = self.program.bodies[entry]
        function = Function(entry, self.program.names[entry])
        self.extra_blocks = []
        leaders = self.leaders(entry, body)
        order = sorted(body)
        current = None
        for position, address in enumerate(order):
            instruction = body[address]
            if current is not None and address in leaders:
                if current.end is None:
                    current.end = ir.Goto(address)
                current = None
            if current is None:
                current = Block(address)
                function.blocks[address] = current
            current.addresses.append(address)
            before, extra = len(current.statements), len(self.extra_blocks)
            ended = self.lift(function, current, instruction)
            for statement in current.statements[before:]:
                statement.origin = address
                if address in PUSHED_CONSTANTS and isinstance(statement, ir.SetTemp) \
                        and statement.temp.name.endswith("_source"):
                    statement.value = ir.const(PUSHED_CONSTANTS[address], statement.temp.bits)
            for block in self.extra_blocks[extra:]:
                for statement in block.statements:
                    statement.origin = address
                if block.end is not None and not hasattr(block.end, "origin"):
                    block.end.origin = address
            if ended is not None:
                # the instruction went on in a block of its own (after an exception's check)
                current = ended
            if current.end is not None and not hasattr(current.end, "origin"):
                current.end.origin = address
            following = key(address + instruction.length)
            if current.end is None and (position + 1 >= len(order) or order[position + 1] != following):
                current.end = ir.TailCall(following) if following in STACK_RESTARTS else self.transfer(entry, following)
                current.end.origin = address
            if current.end is not None:
                current = None
        for block in self.extra_blocks:
            function.blocks[block.label] = block
        self.close_transfers(function)
        self.start_over_at_returns(function, body)
        if SLOT_SWITCHES:
            PushedReturns(self, function).run()
        if entry in self.status_handlers:
            if any(isinstance(block.end, ir.TailCall) or entry in block.successors()
                   for block in function.blocks.values()):
                raise lift.Unsupported(f"{entry:06X}: a TRAP's handler goes on in another function or back to its start, "
                                       "which TRAP_STATUS does not follow")
            kept = keep_status(body[entry])
            for statement in kept:
                statement.origin = entry
            function.blocks[entry].statements[:0] = kept
        # (the code after a stack the C cannot follow, which nothing else in the function reaches, goes)
        reached, work = set(), [entry]
        while work:
            label = work.pop()
            if label not in reached:
                reached.add(label)
                work += function.blocks[label].successors()
        function.blocks = {entry: function.blocks[entry],
                           **{label: block for label, block in function.blocks.items()
                              if label != entry and label in reached}}
        return function

    def leaders(self, entry, body):
        leaders = {entry}
        for address, instruction in body.items():
            following = key(address + instruction.length)
            for target in self.program.successors(instruction):
                if target != following:
                    leaders.add(target)
            if instruction.flow in (dis.FLOW_BRANCH, dis.FLOW_JUMP, dis.FLOW_RETURN) \
                    or address in self.program.register_calls:
                leaders.add(following)
            if instruction.mnemonic in ("divu", "divs", "chk", "trap", "trapv") or waits_for_frame(address):
                leaders.add(following)    # (the exception's call goes on there)
        return leaders & set(body)

    def lost_stack(self, instruction, body):
        """True for an instruction after which the C cannot follow the stack, in code no path reaches: A7 set to a
        value read from memory or worked out (not a place of the stack itself nor a constant), or the function's
        own return address popped into the register a jump with no known target goes through (a routine that
        hands its results back on the stack: 0021E6), or a frame made with LINK"""
        operands = instruction.operands
        if ASSEMBLY_STACKS:
            return False    # (the stack stays in memory there: decompiler/stack.py)
        if instruction.mnemonic == "link":
            return True    # (a frame through a register the stack's slots do not follow: 00218A's)
        if len(operands) != 2 or operands[1].mode != "areg":
            return False
        source, destination = operands
        if destination.reg == "A7" and instruction.mnemonic in ("movea", "move")                 and source.mode not in ("immediate", "abs_short", "abs_long"):
            return True
        if instruction.mnemonic == "movea" and source.mode == "postinc" and source.reg == "A7":
            return any(other.mnemonic == "jmp" and other.operands[0].mode == "indirect"
                       and other.operands[0].reg == destination.reg and not self.analysis.targets(other.address)
                       for other in body.values())
        return False

    def returns_through_link(self, jump, body):
        """True for "jmp (An)" with no known target, An one of LINK_JUMPS_RETURN's, in a routine none of the instructions
        of which writes An: the jump goes back to the address its caller left in An (0199FE)"""
        operand = jump.operands[0]
        return operand.mode == "indirect" and operand.reg in LINK_JUMPS_RETURN and not self.analysis.targets(jump.address)             and all(operand.reg not in analysis.writes(instruction) for instruction in body.values())

    def pops_own_return(self, jump, body):
        """True for "jmp (An)" with no known target in a routine that pops its return address into An
        ("movea.l (A7)+, An") before it, An left alone in between: 008B5A"""
        operand = jump.operands[0]
        if operand.mode != "indirect" or self.analysis.targets(jump.address):
            return False
        for address in sorted(body):
            if address >= jump.address:
                return False
            instruction = body[address]
            source, destination = (instruction.operands + [None, None])[:2] if len(instruction.operands) == 2 \
                else (None, None)
            if instruction.mnemonic == "movea" and source is not None and source.mode == "postinc" \
                    and source.reg == "A7" and destination.mode == "areg" and destination.reg == operand.reg:
                popped = address
                return all(operand.reg not in analysis.writes(body[other])
                           for other in body if popped < other < jump.address)
        return False

    def low_half_written_over(self, instruction):
        """True for a move of memory into a data register whose low half (a long's word, a word's byte) the next
        instruction writes over, without reading it (HALF_READS)"""
        after = self.analysis.instructions.get(instruction.address + instruction.length)
        if after is None or instruction.mnemonic != "move" or after.mnemonic != "move" \
                or (instruction.size, after.size) not in (("l", "w"), ("w", "b")) \
                or instruction.address in self.analysis.effect_reads:
            return False
        source, target = instruction.operands
        other, again = after.operands
        return source.mode in (*MEMORY_MODES, "abs_short", "abs_long") and target.mode == again.mode == "dreg" \
            and again.reg == target.reg and target.reg not in (other.reg, other.index)

    def kept_variable(self, function, instruction):
        """'instruction' of a loop's case with the variable the loop pushed for "(A7)" (CASE_LOOPS)"""
        reads = [operand for operand in instruction.operands if operand.reg == "A7"]
        if not reads or function.entry not in self.program.case_parts:
            return instruction
        kept = self.program.case_parts[function.entry]
        if kept is None:
            return instruction    # (the loop pushes nothing: what the case has on the stack is its own)
        if len(reads) > 1 or reads[0] is not instruction.operands[0] or reads[0].mode != "indirect" \
                or instruction.mnemonic != "movea" or instruction.size != "l":
            raise lift.Unsupported(f"{instruction.address:06X}: a loop's case uses the stack in another way than reading "
                                   "what the loop pushed")
        changed = copy.copy(instruction)
        changed.operands = [dataclasses.replace(reads[0], mode="abs_long", reg="", value=kept), *instruction.operands[1:]]
        return changed

    def transfer(self, entry, target):
        """How execution gets to 'target': a jump in this function, or into another one"""
        target = key(target)
        if target != entry and target in self.entries and target not in CASE_LOOPS:
            return ir.TailCall(target)
        return ir.Goto(target)

    def starts_over(self, entry, target):
        """True if a jump of the function at 'entry' to 'target' leaves everything for it (STACK_RESTARTS)"""
        if target not in STACK_RESTARTS or target == entry or target in CASE_LOOPS and entry in self.program.case_parts:
            return False
        # (one that also runs into it calls it either way)
        return not any(key(address + instruction.length) == target and instruction.flow not in (dis.FLOW_JUMP, dis.FLOW_RETURN)
                       for address, instruction in self.program.bodies[entry].items())

    @staticmethod
    def start_over(target):
        """The statements of a jump to one of STACK_RESTARTS: a stack of its own, and the program goes on there"""
        return [ir.SetReg(lift.SP, ir.const(0)), ir.Effect("start_over", (ir.const(target),))]

    @staticmethod
    def never_returns():
        """The end of the code after a start_over(): for the C, a return"""
        end = ir.Return()
        end.never = True
        return end

    def start_over_at_returns(self, function, body):
        """The returns of a function that may have written over its return address (RETURN_WRITES)"""
        written = [address for address in body if address in RETURN_WRITES and address not in self.ends_there(body)]
        if not written:
            return
        targets = {RETURN_WRITES[address] for address in written}
        entry = function.blocks[function.entry]
        if len(targets) != 1 or any(function.entry in block.successors() for block in function.blocks.values()):
            raise lift.Unsupported(f"{function.entry:06X}: writes over its return address in a way the C has not")
        for label, block in list(function.blocks.items()):
            address = block.addresses[-1] if block.addresses else None
            if not isinstance(block.end, ir.Return) or address is None or body[address].flow != dis.FLOW_RETURN:
                continue
            over, back = Block(("over", label), self.start_over(*targets), self.never_returns()), Block(("back", label), [], block.end)
            over.end.origin = address
            for statement in over.statements:
                statement.origin = address
            block.end = ir.Branch(ir.op("ne", (ir.Stack(RETURN_WRITTEN), ir.const(0)), 1), over.label, back.label)
            block.end.origin = address
            function.blocks[over.label], function.blocks[back.label] = over, back
        begins = ir.SetStack(RETURN_WRITTEN, ir.const(0))
        begins.origin = function.entry
        entry.statements.insert(0, begins)

    def ends_there(self, body):
        """The RETURN_WRITES of 'body' with the return right after them"""
        return {address for address in body if address in RETURN_WRITES
                and getattr(body.get(key(address + body[address].length)), "flow", None) == dis.FLOW_RETURN}

    def close_transfers(self, function):
        """Branch and switch targets in other functions get a block of their own with the tail call"""
        def resolve(target, origin):
            if target in function.blocks:
                return target
            if self.starts_over(function.entry, target):
                label = ("restart", target)
                if label not in function.blocks:
                    function.blocks[label] = Block(label, self.start_over(target), self.never_returns())
                    function.blocks[label].end.origin = origin
                    for statement in function.blocks[label].statements:
                        statement.origin = origin
                return label
            if target in CASE_LOOPS and function.entry != CASE_LOOPS[target][0]:
                label = ("step", target)
                if label not in function.blocks:
                    function.blocks[label] = Block(label, end=ir.Return())
                    function.blocks[label].end.origin = origin
                return label
            if target in self.program.cases and function.entry == CASE_LOOPS[self.program.cases[target][0]][0]:
                label = ("case", target)
                if label not in function.blocks:
                    step = self.program.cases[target][0]
                    call = ir.Call(target=target, return_address=step)
                    function.blocks[label] = Block(label, statements=[call], end=ir.Goto(step))
                    call.origin = function.blocks[label].end.origin = origin
                return label
            if target in self.entries:
                label = ("tail", target)
                if label not in function.blocks:
                    function.blocks[label] = Block(label, end=ir.TailCall(target))
                    function.blocks[label].end.origin = origin
                return label
            if NO_CODE_STOPS and target not in self.analysis.instructions:
                label = ("nowhere", target)
                if label not in function.blocks:
                    statement = self.program.stop(ir.const(target))
                    function.blocks[label] = Block(label, statements=[statement], end=ir.Return())
                    statement.origin = function.blocks[label].end.origin = origin
                return label
            raise lift.Unsupported(f"function {function.entry:06X}: no code at {target:06X}")

        for block in list(function.blocks.values()):
            end = block.end
            origin = block.addresses[-1] if block.addresses else getattr(end, "origin", None)
            if isinstance(end, ir.Goto):
                end.target = resolve(end.target, origin)
            elif isinstance(end, ir.Branch):
                end.target = resolve(end.target, origin)
                end.otherwise = resolve(end.otherwise, origin)
            elif isinstance(end, ir.Switch):
                end.cases = {case: resolve(target, origin) for case, target in end.cases.items()}
            elif isinstance(end, ir.TailCall) and CASE_LOOPS and end.target in self.program.cases:
                block.end = ir.Goto(resolve(end.target, origin))

    # ---- one instruction ----

    def lift(self, function, block, instruction):
        """Lifts 'instruction' into 'block' (its end when it changes the flow). Returns the block the code goes
        on in when the instruction split it (an exception's check), else None."""
        address = instruction.address
        mnemonic = instruction.mnemonic
        following = key(address + instruction.length)
        statements = block.statements
        if CASE_LOOPS:
            instruction = self.kept_variable(function, instruction)
        if address in INTERRUPT_RETURNS:
            statements.append(ir.Effect("interrupt_returns_to", (ir.const(INTERRUPT_RETURNS[address]),)))
            return None
        if address in RETURN_WRITES:
            if address in self.ends_there({address: instruction, following: self.analysis.instructions[following]}):
                statements += self.start_over(RETURN_WRITES[address])
                block.end = self.never_returns()
            else:
                statements.append(ir.SetStack(RETURN_WRITTEN, ir.const(1)))
            return None
        if address in self.saved:
            return None    # (the interrupted code's registers, which the C keeps in its own variables)
        if INTERRUPT_STACK_SWITCH and INTERRUPT_STACK_SWITCH[0] <= address < INTERRUPT_STACK_SWITCH[1]:
            return None    # (the return frame moved to the user's stack: the C has no stack)
        if address == FRAME_WAIT:
            statements.append(ir.Effect("frame_wait", ()))
        elif address in OTHER_FRAME_WAITS:
            statements.append(ir.Effect("frame_wait", (ir.const(address),)))

        if self.lost_stack(instruction, self.program.bodies[function.entry]):
            # (the program would go on with a stack the C does not have: it stops)
            statements.append(ir.Effect("lost_stack", (ir.const(address),)))
            block.end = ir.Return()
            return None
        if address in self.program.register_calls:
            routine, back, _ = self.program.register_calls[address]
            statements.append(ir.Call(target=routine, return_address=back))
            block.end = ir.Goto(back)
            return None
        if address in self.program.register_returns:
            block.end = ir.Return()
            return None
        if mnemonic in ("bra", "jmp") and instruction.target is not None \
                and self.starts_over(function.entry, key(instruction.target)):
            statements += self.start_over(key(instruction.target))
            block.end = self.never_returns()
            return None
        if mnemonic == "bra" or (mnemonic == "jmp" and instruction.target is not None):
            block.end = self.transfer(function.entry, instruction.target)
            return None
        if mnemonic == "bcc":
            block.end = ir.Branch(lift.condition_of(instruction.condition), key(instruction.target), following)
            return None
        if mnemonic in ("bsr", "jsr"):
            if instruction.target is not None:
                for name, (offset, _) in STACK_ARGUMENTS.get(key(instruction.target), {}).items():
                    place = ir.op("add", (ir.Reg(lift.SP, 32), ir.const(offset)), 32)
                    statements.append(ir.SetReg(STACK_ARGUMENT_REGISTERS[name], ir.zext(ir.Load(place, 8), 32)))
                statements.append(ir.Call(target=key(instruction.target), return_address=following))
                return None
            lifter = lift.Lifter(instruction, prefix=f"t{address:06X}_")
            target = lifter.bound(lifter.address_only(instruction.operands[0], "target"), "target")
            statements += lifter.statements
            choices = tuple(self.analysis.targets(address))
            if not choices:
                raise lift.Unsupported(f"{address:06X}: {instruction.text} goes to no code the analysis finds")
            statements.append(ir.Call(address=target, choices=choices, return_address=following))
            return None
        if mnemonic == "jmp" and LINK_JUMPS_RETURN and self.returns_through_link(instruction,
                                                                                 self.program.bodies[function.entry]):
            block.end = ir.Return()
            return None
        if mnemonic == "jmp" and ASSEMBLY_STACKS and self.pops_own_return(instruction, self.program.bodies[function.entry]):
            # (back through the register the routine popped its return address into: a return whose address
            # is off the stack already, stack.py's return_popped)
            block.end = ir.Return()
            block.end.return_popped = True
            return None
        if mnemonic == "jmp":
            lifter = lift.Lifter(instruction, prefix=f"t{address:06X}_")
            target = lifter.address_only(instruction.operands[0], "target")
            statements += lifter.statements
            choices = self.analysis.targets(address)
            # (none: code no path reaches, after a stack the C cannot follow; the C writer refuses one it reaches)
            if not choices and UNKNOWN_JUMPS_STOP:
                statements.append(self.program.stop(target))
                block.end = ir.Return()
                return None
            if SLOT_SWITCHES and choices and instruction.operands[0].mode == "pc_index":
                # (the switch is on the index, what the code adds to where the slots are)
                operand = instruction.operands[0]
                first = key(operand.base + operand.disp)
                block.end = ir.Switch(lift.Lifter(instruction).index_value(operand), {choice - first: choice for choice in choices})
                return None
            block.end = ir.Switch(target, {choice: choice for choice in choices}) if choices else ir.ComputedJump(target)
            return None
        if mnemonic in ("rts", "rtr", "rte"):
            if mnemonic == "rte" and function.entry in self.status_handlers:
                statements += put_back_status()
            elif mnemonic == "rte":
                statements.append(ir.Effect("return_from_exception", ()))
            block.end = ir.Return()
            return None
        if mnemonic in ("link", "unlk") and ASSEMBLY_STACKS:
            statements += frame_statements(instruction)
            return None
        if mnemonic == "movem" and self.stack_movem(statements, instruction):
            return None
        if mnemonic == "dbcc":
            return self.decrement_and_branch(block, instruction)

        lifter = (LongPush if pushes_long(instruction) else lift.Lifter)(instruction, prefix=f"t{address:06X}_")
        try:
            lift.lift_instruction(lifter, instruction)
        except lift.Unsupported as problem:
            raise lift.Unsupported(f"{address:06X}: {problem}") from problem
        control = lifter.control
        lifted = [self.shift(statement) for statement in lifter.statements]
        if HALF_READS and self.low_half_written_over(instruction):
            for statement in lifted:
                ir.map_statement(statement, high_half)
        if address in self.analysis.effect_reads:
            # (the device's reads stay, their values used or not: Effect read keeps each one)
            lifted += [ir.Effect("read", (statement.temp,)) for statement in lifted
                       if isinstance(statement, ir.SetTemp) and isinstance(statement.value, ir.Load)]
        if address in STACK_ARGUMENT_READS:
            given = ir.trunc(ir.Reg(STACK_ARGUMENT_READS[address], 32), 8)
            before = repr(lifted)
            places = {statement.temp.name for statement in lifted if isinstance(statement, ir.SetTemp)
                      and ir.Reg(lift.SP, 32) in ir.walk(statement.value)}
            for statement in lifted:
                ir.map_statement(statement, lambda node: given if isinstance(node, ir.Load) and node.bits == 8 and any(
                    part == ir.Reg(lift.SP, 32) or isinstance(part, ir.Temp) and part.name in places
                    for part in ir.walk(node.address)) else None)
            if repr(lifted) == before:
                raise lift.Unsupported(f"{address:06X}: {instruction.text} reads no byte of the stack (STACK_ARGUMENTS)")
        ended = None
        writes_sr = False
        exception = None    # (condition, handler, where it goes on) of the exception the instruction may take
        for position, statement in enumerate(lifted):
            if isinstance(statement, ir.Effect) and statement.name == "exception_if":
                condition, vector, pc = statement.args
                if vector.value == lift.VECTOR_PRIVILEGE and self.supervisor(address):
                    continue    # (run in supervisor mode only)
                if isinstance(condition, ir.Const) and not condition.value:
                    continue
                if exception is not None:
                    raise lift.Unsupported(f"{address:06X}: {instruction.text} takes two exceptions")
                exception = (condition, key(self.mem.r32(4 * vector.value)), key(pc.value))
                continue
            if exception is not None:
                # what the instruction does after the check happens only when the exception is not taken: the
                # registers and flags it writes keep their values when it is (the same block: the instruction's
                # temporaries are its own)
                taken = exception[0]
                if isinstance(statement, ir.SetReg):
                    statement = ir.SetReg(statement.index, ir.op("select", (taken, ir.Reg(statement.index),
                                                                          statement.value), 32))
                elif isinstance(statement, ir.SetFlag):
                    statement = ir.SetFlag(statement.name, ir.op("select", (taken, ir.Flag(statement.name),
                                                                          statement.value), 1))
                elif not isinstance(statement, ir.SetTemp):
                    raise lift.Unsupported(f"{address:06X}: {instruction.text} writes memory after its exception")
            if isinstance(statement, ir.Effect) and statement.name == "write_sr":
                writes_sr = True
                value = statement.args[0]
                block.statements.append(statement)
                for name in lift.FLAGS:
                    block.statements.append(ir.SetFlag(name, ir.bit(value, lift.FLAG_BITS[name])))
                continue
            block.statements.append(statement)
        if exception is not None:
            # the exception: its handler runs, then the code goes on after the instruction
            condition, handler, resume = exception
            if mnemonic == "trap" and handler in self.status_handlers:
                # a TRAP that comes back (always taken): RTE gives the code its own flags back
                flags = [(name, ir.Temp(f"t{address:06X}_{number}_kept", 1))
                         for number, name in enumerate(lift.FLAGS, 1)]
                block.statements += [ir.SetTemp(kept, ir.Flag(name)) for name, kept in flags]
                block.statements.append(ir.Call(target=handler, return_address=resume))
                block.statements += [ir.SetFlag(name, kept) for name, kept in flags]
                return None
            taken = ("exception", address)
            # (NO_CODE_STOPS: a vector that leads to no instruction)
            call = self.program.stop(ir.const(handler)) if NO_CODE_STOPS and handler not in self.entries \
                else ir.Call(target=handler, return_address=resume)
            self.extra_blocks.append(Block(taken, [call], ir.Goto(resume)))
            if control.kind != "next":
                raise lift.Unsupported(f"{address:06X}: {instruction.text} takes an exception and changes the flow")
            block.end = ir.Branch(condition, taken, following)
            return None
        target_block = ended or block
        if control.kind == "branch":
            # DBcc
            target_block.end = ir.Branch(control.condition, key(control.target), following)
        elif control.kind != "next":
            raise lift.Unsupported(f"{address:06X}: {instruction.text}")
        elif writes_sr or waits_for_frame(address):
            target_block.statements.append(ir.Effect("take_interrupts", ()))
        if ended is not None and ended.end is None:
            ended.end = ir.Goto(following)
        return ended

    def decrement_and_branch(self, block, instruction):
        """DBcc: when the condition holds, on to the next instruction; else the counter's low word goes down by one,
        and the loop goes on to the target unless it went past 0. DBRA (DBF) only counts. Returns the block the
        counting is in when the condition needed one of its own."""
        address = instruction.address
        following = key(address + instruction.length)
        counter = lift.register(instruction.operands[0].reg)
        counting = block
        if instruction.condition != "f":
            counting = Block(("count", address))
            self.extra_blocks.append(counting)
            block.end = ir.Branch(lift.condition_of(instruction.condition), following, counting.label)
        low = ir.Temp(f"t{address:06X}_1_counter", 16)
        counting.statements.append(ir.SetTemp(low, ir.op("sub", (ir.trunc(ir.Reg(counter), 16), lift.const(1, 16)), 16)))
        kept = ir.op("and", (ir.Reg(counter), lift.const(0xFFFF0000)), 32)
        counting.statements.append(ir.SetReg(counter, ir.op("or", (kept, ir.zext(low, 32)), 32)))
        counting.end = ir.Branch(ir.op("ne", (low, lift.const(0xFFFF, 16)), 1), key(instruction.target), following)
        return None

    def supervisor(self, address):
        return any(first <= address < stop for first, stop in SUPERVISOR_CODE)

    def stack_movem(self, statements, instruction):
        """MOVEM of registers to or from the stack (-(A7), (A7)+): longs and words in the order the registers
        are, the stack pointer moved once, as the decompiler's slots read them (the bus's order of the halves
        of a long does not matter to the stack, which the C does not have). False for any other MOVEM."""
        first, second = instruction.operands
        size = 4 if instruction.size == "l" else 2
        bits = size * 8
        if first.mode == "reglist" and second.mode == "predec" and second.reg == "A7":
            registers = [lift.register(name) for name in first.registers]
            for position, index in enumerate(registers):
                place = ir.op("sub", (ir.Reg(lift.SP), lift.const(size * (len(registers) - position))), 32)
                statements.append(ir.Store(place, ir.trunc(ir.Reg(index), bits), bits))
            statements.append(ir.SetReg(lift.SP, ir.op("sub", (ir.Reg(lift.SP), lift.const(size * len(registers))), 32)))
            return True
        if second.mode == "reglist" and first.mode == "postinc" and first.reg == "A7":
            registers = [lift.register(name) for name in second.registers]
            temps = []
            for position, index in enumerate(registers):
                place = ir.op("add", (ir.Reg(lift.SP), lift.const(size * position)), 32) if position else ir.Reg(lift.SP)
                temp = ir.Temp(f"t{instruction.address:06X}_{position + 1}_saved", bits)
                statements.append(ir.SetTemp(temp, ir.Load(place, bits)))
                temps.append((index, temp))
            for index, temp in temps:
                statements.append(ir.SetReg(index, ir.sext(temp, 32)))
            statements.append(ir.SetReg(lift.SP, ir.op("add", (ir.Reg(lift.SP), lift.const(size * len(registers))), 32)))
            return True
        return False

    @staticmethod
    def shift(statement):
        """A shift by a constant count (LSL, LSR, ASL, ASR #n) as the decompiler's operators: shl, shr, sar, and
        the bit shifted out last as the carry; a constant widened or cut, the constant it is"""
        def change(node):
            if isinstance(node, ir.Op) and node.name in ("sext", "zext", "trunc") and isinstance(node.args[0], ir.Const):
                value = node.args[0]
                if node.name == "sext" and value.value >> (value.bits - 1) & 1:
                    return ir.const(value.value | (ir.MASKS[node.bits] & ~ir.MASKS[value.bits]), node.bits)
                return ir.const(value.value, node.bits)
            if not (isinstance(node, ir.Op) and node.name.startswith("helper:")):
                return None
            name = node.name[7:]
            base, _, part = name.partition("_")
            if base not in SHIFTS or not isinstance(node.args[1], ir.Const) or not node.args[1].value:
                return None
            value, count = node.args[0], node.args[1].value
            bits = value.bits
            if count > bits:
                return None
            if part == "":
                if count == bits:
                    return None
                operation = {"lsl": "shl", "asl": "shl", "lsr": "shr", "asr": "sar"}[base]
                return ir.op(operation, (value, ir.const(count, 8)), bits)
            if part == "cy":
                if base in ("lsl", "asl"):
                    return ir.bit(value, bits - count)
                return ir.bit(value, count - 1)
            return None
        ir.map_statement(statement, change)
        return statement
