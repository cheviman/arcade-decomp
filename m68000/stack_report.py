# license:BSD-3-Clause
# copyright-holders:Sebastian Toyos
"""
Name:        stack_report.py
Description: what the decompiler makes of a 68000 program's stack (the profile's ASSEMBLY_STACKS), as a list
Version:     0.1.1
Created:     30-11-2026
Modified:    30-11-2026
Author:      Sebastian Toyos

decompile.py --stacks prints it once the analysis has lifted the functions and followed their stack, before the
data flow and with nothing written: a check of a change to decompiler/stack.py that does not wait for the C.
  - the functions whose stack is in memory, with what each leaves on it (decompiler/stack.py, Returns: SP from where
    it was before the call) and any other way back it has;
  - the ones that may leave their caller (they set left_caller, or jump to one that does), and where;
  - the ones that look at left_caller after a call, by the function they call;
  - the jumps to another function with SP away from the return address, with what each does there (the slots do
    not check them: Returns does), and the calls of a function that leaves its caller, by SP at the call: one
    level each, or what the C cannot say has it;
  - what the C cannot say, with which the decompiler stops.
"""
from decompiler import stack
from v60 import ir


def ways_text(returns, entry):
    """A function's ways back in words"""
    ways = returns.ways[entry]
    back = returns.comes_back(entry)
    found = [f"leaves {stack.signed(back)}" if back else "never comes back to its caller"]
    if (None, None) in ways:
        found.append("a return where SP is not followed")
    found += [f"goes back past its caller, SP {stack.signed({left})}"
              for at, left in sorted((way for way in ways if way[0] is not None and way[0] > 0), key=str)]
    found += [f"returns to what it pushed, SP {stack.signed({left})}"
              for at, left in sorted((way for way in ways if way[0] is not None and way[0] < 0), key=str)]
    return "; ".join(found)


def lines(built, returns, exiting, problems):
    """The list, from the functions once decompile.py's follow_stacks has gone through them, and what it gives"""
    memory = {entry for entry, function in built.items() if getattr(function, "memory_stack", False)}
    found = [f"stack in memory: {len(memory)} functions"]
    found += [f"  {entry:06X}  {built[entry].name}: {ways_text(returns, entry)}" for entry in sorted(memory)]

    found += ["", f"may leave their caller: {len(exiting)} functions"]
    for entry in sorted(exiting):
        function = built[entry]
        # (the jumps that leave are calls and returns by now: link_caller_exits)
        ends = sorted({returns.where(label, block.end) for label, block in function.blocks.items()
                       if getattr(block.end, "leaves_caller", False)})
        jumps = sorted({block.end.target & 0xFFFFFF for block in function.blocks.values()
                        if isinstance(block.end, ir.TailCall) and block.end.target & 0xFFFFFF in exiting})
        found.append(f"  {entry:06X}  {function.name} ({'memory' if entry in memory else 'slots'}): " + "; ".join(
            (["its own, at " + " ".join(ends)] if ends else [])
            + (["by its jump to " + " ".join(f"{target:06X}" for target in jumps)] if jumps else [])))

    looking = {}
    for entry, function in built.items():
        for block in function.blocks.values():
            for statement in block.statements:
                if isinstance(statement, ir.Call):
                    for target in stack.call_targets(statement) & exiting:
                        looking.setdefault(target, set()).add(entry)
    every = set().union(*looking.values())
    found += ["", f"look at left_caller after a call: {len(every)} functions"]
    for target in sorted(looking):
        found.append(f"  of {target:06X}: {len(looking[target])}: "
                     + " ".join(f"{entry:06X}" for entry in sorted(looking[target])))

    moved = []
    for entry in sorted(built):
        for label, places in returns.ends[entry].items():
            end = returns.blocks[entry][label].end
            away = {place for place in places if place}
            if isinstance(end, ir.TailCall) and away:
                moved.append(f"  {entry:06X}  {built[entry].name} ({'memory' if entry in memory else 'slots'}), at "
                             f"{returns.where(label, end)}, to {end.target & 0xFFFFFF:06X} with SP at "
                             f"{stack.signed(away)}"
                             + (": leaves its caller" if True in returns.leaves(entry, label) else ""))
    found += ["", f"jumps with SP away from the return address: {len(moved)}"] + moved

    levels = {}
    for entry, calls in returns.calls.items():
        for (label, index), places in calls.items():
            for target in stack.call_targets(returns.blocks[entry][label].statements[index]):
                for at in {at for at, _ in returns.ways_of(target) if at is not None and at > 0}:
                    for place in places:
                        levels.setdefault((target, at, place), set()).add(entry)
    found += ["", "calls of a function that goes back past its caller:"]
    found += [f"  {target:06X} (back through {at:+d} of its own return address) with SP at "
              f"{stack.signed({place})}: {len(entries)} functions"
              for (target, at, place), entries in sorted(levels.items(), key=str)]
    return found + ["", f"what the C cannot say: {len(problems)}"] + [f"  {problem}" for problem in problems]
