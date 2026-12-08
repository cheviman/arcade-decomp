"""memory.TASK_START_FRAMES: a table of the program's data that is a task's first interrupt frame (the V70's, as RETIS
takes it: R0-R28, the PC, the PSW), which the original copies into a stack of the work RAM for the VBLANK's task swap
to return into, is the C function that starts the task as the frame says: the copy is task_start(NAME), the runtime's,
which runs NAME when the swap first takes the task up; NAME (table.c) sets the registers the whole program shares that
the frame holds (screen = &game->screen_1, ...) and calls the function at the frame's PC. A frame whose PSW is not the
one the runtime starts a task with, whose PC is no function's, that sets a register the C keeps nowhere (other than
the constant ones, signatures.CONSTANT), a copy of it that is no whole frame into the work RAM, or none, stops the
decompile."""
from v60 import ir

from . import memory, signatures

FRAME_WORDS = 31    # (R0-R28, the PC, the PSW)
FRAME_PC, FRAME_PSW = 29, 30
START_PSW = 0x00040000    # (the PSW the runtime starts a task with, runtime/src/game.c's TASK_START_PSW: the interrupts on)


def stop(reason):
    raise SystemExit(f"TASK_START_FRAMES: {reason}")


def copy_line(writer, text, unit, dest, count, downward, ends):
    """The line for the copy of the frame 'text' (one of memory.TASK_START_FRAMES) 'count' units 'unit' bytes wide
    into 'dest': task_start(NAME)."""
    if downward or ends or not isinstance(count, ir.Const) or count.value * unit != FRAME_WORDS * 4 \
            or not isinstance(dest, ir.Const) or not memory.work_ram(dest.value):
        stop(f"{writer.function.name}: a copy of {text} that is no whole frame into the work RAM")
    writer.emitter.__dict__.setdefault("task_starts_used", set()).add(text)
    return [f"task_start({memory.TASK_START_FRAMES[text]});"]


def start_functions(program, emitter, named, names, rom_value):
    """(the C of the start functions for table.c, their prototypes for game.h)."""
    from . import emit    # (which imports this module)
    used = getattr(emitter, "task_starts_used", set())
    lines, prototypes = [], []
    for table, name in sorted(memory.TASK_START_FRAMES.items()):
        found = [(address, item) for address, item in named.tables.items() if item.name == table]
        if len(found) != 1 or found[0][1].bits != 32 or found[0][1].count != FRAME_WORDS:
            stop(f"{table} is no table of a frame's {FRAME_WORDS} 32-bit words")
        if table not in used:
            stop(f"no copy of {table} into the work RAM")
        if name in names.values():
            stop(f"{name} is a function of the program's")
        address = found[0][0]
        words = [rom_value(program, address + 4 * index, 32) for index in range(FRAME_WORDS)]
        if words[FRAME_PSW] != START_PSW:
            stop(f"{table}'s PSW is {words[FRAME_PSW]:08X}, not the {START_PSW:08X} the runtime starts a task with")
        pc = words[FRAME_PC]
        if pc not in names:
            stop(f"{table}'s PC {pc:06X} is no function's")
        body, set_registers = [], []
        for register in range(FRAME_PC):
            value = words[register]
            if register in signatures.CONTEXT:
                struct = emitter.pointer_struct(register)
                if struct is None:
                    text = f"0x{value:X}u" if value else "0u"
                elif value == 0:
                    text = "NULL"
                else:
                    text = emit.state_place(value, struct, emitter.layouts)
                    if text is None:
                        stop(f"{table} sets R{register} to {value:06X}, no {struct} of the state's")
                body.append(f"\t{emitter.context_name(register)} = {text};")
                set_registers.append(f"R{register}")
            elif value != signatures.CONSTANT.get(register, 0):
                stop(f"{table} sets R{register} to {value:X}, which the C keeps nowhere")
        call = f"call_{names[pc]}" if emitter.wrapper(pc) is not None else names[pc]
        body.append(f"\t{call}();")
        lines += [f"/* The start of the task the frame {table} describes (the original copies the frame into the",
                  "   task's stack, for the VBLANK's task swap to return into): the registers the whole program shares "
                  "as",
                  f"   the frame has them ({', '.join(set_registers)}), then {names[pc]} (task_start: the runtime "
                  "runs it with",
                  "   the interrupts on, the frame's PSW) */",
                  f"void {name}(void)", "{"] + body + ["}", ""]
        prototypes.append(f"void {name}(void);")
    return "\n".join(lines), prototypes


def frame_ready_place(writer, node):
    """C of the place of the byte of the state the wait for a frame polls at the constant 'node'
    (memory.FRAME_WAIT_PLACES): &game->frame_ready."""
    found = writer.variable_at(node.value, 8) if isinstance(node, ir.Const) else None
    if found is None or found[1] != 8:
        raise SystemExit(f"FRAME_WAIT_PLACES: {writer.function.name}: the wait for a frame polls no byte of the state "
                         "the C names")
    writer.emitter.__dict__.setdefault("frame_wait_places_used", set()).add(writer.function.name)
    return f"&{found[0]}"
