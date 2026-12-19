"""memory.LEVEL_STACK_LOADS, TASK_START_PLACES, STATE_BYTE_PAGES and CONTEXT_LEFT_OUT (step 9, r9d): the work RAM's addresses the C writes only for the
V70's stacks, which the C does not have.

LEVEL_STACK_LOADS: an LDPR of a constant into the stack pointer of a privilege level (the privileged registers 1-4,
L0SP-L3SP) prints nothing. OutRunners' boot gives levels 1-3 the stack 210000 (load_privileged(2u, 0x210000u) ...); the
program runs at level 0 only, never reads those registers back (no STPR), and the C's functions run on native stacks.
TASK_START_PLACES: a store of a constant into one of the state's variables where the original keeps the waiting task's
stack pointers prints nothing, after the function's task_start(): the runtime starts the new task from task_start (its
game.c switches to a fresh task at the next swap), not from the frame's address. OutRunners' boot and second_task write
the second task's first interrupt frame's place (21FF84) into waiting_task_frame and its stack (21F800) into
waiting_task_stack, the bytes the state compare leaves out (runtime/include/s32/machine.h, S32_TASK_STACKS).

STATE_BYTE_PAGES (memory.py's row, check_state_pages): a byte of a record of the ROM that is the low byte of a place of
the state in a page of 256 (STATE_BYTE_MEMBERS) has its page as the offset of the state's variable at its start, not as
its address: OutRunners' output test outputs, 20E000, offsetof(struct game, waiting_task_frame).
CONTEXT_LEFT_OUT (context_kept): a register the program shares that no function's C names is left out of the globals
table.c and game.h declare and of game_context[], the runtime's copy for each task: OutRunners' R32, the stack pointer
(21F400 after boot), as no function keeps its stack in memory.

Refused: an option's register or variable written with what is no constant; a variable's constant store with no
task_start() before it in the function; a variable read by the C (its address taken, as the boot's clear of the work
RAM takes it, is no read); a read of a privileged register (read_privileged) anywhere in the program; a
register that is no level's stack; after the C, an entry of the options that took nothing."""
import re

from . import memory

LEVEL_STACKS = range(1, 5)    # (L0SP, L1SP, L2SP, L3SP: the V60's privileged registers 1-4)
taken = set()    # ("load", register) and ("place", variable) of what was taken out: check_used


def check_options():
    for register in sorted(memory.LEVEL_STACK_LOADS):
        if register not in LEVEL_STACKS:
            raise SystemExit(f"LEVEL_STACK_LOADS: privileged register {register} is no level's stack pointer (1-4)")
    for name in sorted(memory.TASK_START_PLACES):
        if not re.fullmatch(r"\w+", name):
            raise SystemExit(f"TASK_START_PLACES: {name!r} is no variable's name")


def rewrite(text, name):
    """The function's C without the loads and stores the options take out."""
    if not memory.LEVEL_STACK_LOADS and not memory.TASK_START_PLACES:
        return text
    if memory.LEVEL_STACK_LOADS and "read_privileged(" in text:
        raise SystemExit(f"LEVEL_STACK_LOADS: {name} reads a privileged register (read_privileged)")
    lines, kept, started = text.split("\n"), [], False
    for line in lines:
        if "task_start(" in line:
            started = True
        load = re.fullmatch(r"\t+load_privileged\((\d+)u, (.*)\);", line)
        if load is not None and int(load.group(1)) in memory.LEVEL_STACK_LOADS:
            if not re.fullmatch(r"0x[0-9A-F]+u", load.group(2)):
                raise SystemExit(f"LEVEL_STACK_LOADS: {name} loads privileged register {load.group(1)} with "
                                 f"{load.group(2)}, no constant")
            taken.add(("load", int(load.group(1))))
            continue
        store = re.fullmatch(r"\t+\w+->(\w+) (\S*)= (.*);", line)
        if store is not None and store.group(1) in memory.TASK_START_PLACES:
            if store.group(2) or not re.fullmatch(r"0x[0-9A-F]+u", store.group(3)):
                raise SystemExit(f"TASK_START_PLACES: {name} writes {store.group(1)} with "
                                 f"{store.group(2)}= {store.group(3)}, no constant")
            if not started:
                raise SystemExit(f"TASK_START_PLACES: {name} writes {store.group(1)} with no task_start() before it")
            taken.add(("place", store.group(1)))
            continue
        for other in re.finditer(r"(&?)\w+->(\w+)\b", line):
            if other.group(2) in memory.TASK_START_PLACES and not other.group(1):
                raise SystemExit(f"TASK_START_PLACES: {name} reads {other.group(2)}: {line.strip()}")
        kept.append(line)
    return "\n".join(kept)


def check_used():
    for register in sorted(memory.LEVEL_STACK_LOADS):
        if ("load", register) not in taken:
            raise SystemExit(f"LEVEL_STACK_LOADS: no function loads privileged register {register} with a constant")
    for name in sorted(memory.TASK_START_PLACES):
        if ("place", name) not in taken:
            raise SystemExit(f"TASK_START_PLACES: no function writes {name} with a constant after task_start()")


def context_kept(context, emitter, texts, names):
    """'context' (signatures.CONTEXT: the registers the program shares, globals of the C) without the registers of
    memory.CONTEXT_LEFT_OUT, which table.c and game.h do not declare and game_context[] (the runtime's copy of them
    for each task) does not hold: registers of numbers no function's C names (OutRunners' R32, the stack pointer: no
    function keeps its stack in memory, decompiler/stack.py). Refused: a register the program does not share, one the
    C keeps a pointer in, one a function's C names."""
    for index in sorted(memory.CONTEXT_LEFT_OUT):
        if index not in context:
            raise SystemExit(f"CONTEXT_LEFT_OUT: R{index} is no register the program shares")
        if emitter.pointer_struct(index) is not None:
            raise SystemExit(f"CONTEXT_LEFT_OUT: R{index} holds a pointer the C keeps")
        name = emitter.context_name(index)
        for entry, text in sorted(texts.items()):
            if re.search(rf"\b{name}\b", text):
                raise SystemExit(f"CONTEXT_LEFT_OUT: {names.get(entry, hex(entry))} names R{index}, {name}")
    return [index for index in context if index not in memory.CONTEXT_LEFT_OUT]


def check_state_pages(known):
    """memory.STATE_BYTE_PAGES: each member is one of STATE_BYTE_MEMBERS', and its variable the state's (symbols.txt's
    "var") at the start of the member's page."""
    for member, variable in sorted(memory.STATE_BYTE_PAGES.items()):
        if member not in memory.STATE_BYTE_MEMBERS:
            raise SystemExit(f"STATE_BYTE_PAGES: {member} is no member of STATE_BYTE_MEMBERS")
        page = memory.STATE_BYTE_MEMBERS[member][1]
        found = known.variables.get(page)
        name = found[0] if isinstance(found, tuple) else found
        if name != variable:
            raise SystemExit(f"STATE_BYTE_PAGES: {member}'s page {page:06X} starts at {name or 'no variable'}, "
                             f"not {variable}")
