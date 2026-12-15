"""A scratch context register whose one value that one boundary function leaves to another is what given functions hand
back in it (memory.SCRATCH_CARRIERS).

Where a scratch context register (signatures.SCRATCH_CONTEXT) is read by a boundary function where it starts (an
object's handler, which the object loop runs after the one before), what it reads is what the code run before left in
it, so the end of every boundary function leaves the register to what runs next (dataflow.Program.scratch_end) and
each is a global user of it (decompile.global_users). OutRunners' R14: road_surface_update hands it to
road_surface_lines, which keeps its top half in the stripe it puts in the state (road_surface.skipped_stripe), and
what it reads there is what player_car_project_road handed back last (player_car_update and player_car_move keep it):
the object loop runs the screen's car right before its road surface. With memory.SCRATCH_CARRIERS that one value is
all the register carries from one boundary function to the next: the end of a boundary function that reaches no
carrier through its calls leaves it to nothing (flow.quiet, as memory.SCRATCH_SLOT_ENDS' ends), and so is no global
user of it for its end; the ones that reach a carrier keep their end, and the readers read the global where they start.
A call through a memory slot reads of the register nothing but that global (dataflow.Program.call_reads,
flow.carried): what the code before the call left in it otherwise is no value a handler takes.
The functions that call a carrier are global users of the register (decompile.global_users), so that what a
carrier hands back goes into the global where it is called, as the original leaves it in the register, and their
callers are global users in turn (a tail call into one hands back nothing the caller must catch).

What the core cannot prove is the order the object loop runs the handlers in (the game's), so that what a reader reads
is what a carrier handed back last: the frame-by-frame comparison does. What it proves (check): each carrier hands the
register back, each reader reads it where it starts, and no other boundary function does (one would read the global,
which only the carriers and the readers set, where the original reads what the code before left). Those are the
functions a memory slot holds (the handlers): a task's start reads what its frame gives it, and one that runs the object
loop reads the global where it starts as the loop does.
"""
from v60 import ir

from . import memory


def stop(message):
    raise SystemExit(f"SCRATCH_CARRIERS: {message}")


def entries_of(program, built, names):
    entries = {program.names.get(entry): entry for entry in built}
    for name in names:
        if name not in entries:
            stop(f"{name} is no function")
    return {entries[name] for name in names}


def callees(built, flow, entry):
    """The functions 'entry' calls or jumps to directly (not through a memory slot)."""
    found = set()
    for block in built[entry].blocks.values():
        for statement in block.statements + [block.end]:
            if isinstance(statement, ir.Call) and statement.slot is None:
                found |= set(flow.call_targets(statement))
            elif isinstance(statement, ir.TailCall):
                found.add(statement.target)
    return found & set(built)


def quiet(program, built, flow):
    """Before the data flow is solved: the end of each boundary function that reaches no carrier of a register
    through its direct calls leaves that register to nothing (flow.quiet)."""
    for index, (carriers, readers) in sorted(memory.SCRATCH_CARRIERS.items()):
        if index not in flow.scratch:
            stop(f"R{index} is no scratch context register")
        carried = entries_of(program, built, carriers)
        entries_of(program, built, readers)
        reaching = set()
        for entry in sorted(flow.boundaries & set(built)):
            seen, pending = {entry}, [entry]
            while pending:
                for callee in callees(built, flow, pending.pop()):
                    if callee not in seen:
                        seen.add(callee)
                        pending.append(callee)
            if seen & carried:
                reaching.add(entry)
            else:
                flow.quiet[entry] = frozenset(flow.quiet.get(entry, ())) | {index}
        if not reaching:
            stop(f"no boundary function reaches {', '.join(sorted(carriers))} for R{index}")
        flow.carried = flow.carried | {index}
        flow.carrier_callers[index] = {entry for entry in built if callees(built, flow, entry) & carried}


def check(program, built, flow):
    """Once the data flow is solved: each carrier hands the register back, each reader reads it where it starts, and
    no other function a memory slot holds does."""
    name = lambda entry: program.names.get(entry, f"{entry:06X}")    # noqa: E731
    for index, (carriers, readers) in sorted(memory.SCRATCH_CARRIERS.items()):
        for entry in sorted(entries_of(program, built, carriers)):
            if not any(variable[:2] == ("r", index) for variable in flow.summaries[entry].writes):
                stop(f"{name(entry)} hands back no R{index}")
        read = entries_of(program, built, readers)
        for entry in sorted(read):
            if not any(variable[:2] == ("r", index) for variable in flow.combine([entry])[0]):
                stop(f"{name(entry)} reads no R{index} where it starts")
        held = set().union(*flow.slot_targets.values()) if flow.slot_targets else set()
        for entry in sorted((held & set(built)) - read):
            if any(variable[:2] == ("r", index) for variable in flow.combine([entry])[0]):
                stop(f"{name(entry)} reads R{index} where it starts, and is no reader")
