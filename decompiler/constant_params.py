# license:BSD-3-Clause
# copyright-holders:Sebastian Toyos
"""
Name:        constant_params.py
Description: the registers that hold the same constant every time a function is called, written as that constant
Version:     0.1.0
Created:     23-12-2026
Modified:    23-12-2026
Author:      Sebastian Toyos

A program that keeps the address of a chip in a register for a whole stage of its work ("lea $80000, A6", then calls of
calls that write (A6)) gives every one of those functions a parameter that is always the same. settle() follows the
constants through the calls: what a register holds where a function starts is known when every call and jump to it brings
the same constant, and a function no call of the program is seen to reach (a handler, code nothing calls) starts with
nothing known. Each read of a register that holds a constant on every way to it is then the constant itself, so that the
parameter goes, and the access reads by the name of what is there. Only reads change: what a function writes, hands back
and leaves alone stays as it was. A driver runs it once the data flow is solved, and solves it again.
"""
from . import expressions
from v60 import ir

STACK_POINTERS = (15, 31, 32)    # (the 68000's, and the stack's in memory, stack.MEMORY_SP: no constant of theirs is one)


def constant(value, known, temps):
    """'value' with the registers and temporaries known to be constants in it, simplified"""
    def change(node):
        if isinstance(node, ir.Reg):
            return known.get(node.index)
        if isinstance(node, ir.Temp):
            return temps.get(node.name)
        return None
    if not isinstance(value, (ir.Reg, ir.Temp, ir.Op)):
        return value
    value = ir.rebuild(value, change)
    return ir.rebuild(value, expressions.simplify_node) if isinstance(value, ir.Op) else value


class Constants:
    """The constants of the registers of 'built' ({entry: function}); 'open_entries' start with nothing known"""

    def __init__(self, flow, built, open_entries):
        self.flow = flow
        self.built = built
        self.starts = {entry: {} for entry in open_entries}    # {function: {register: constant}}, once one is seen
        self.before = {}                                       # {(function, block): the same where a block starts}

    def meet(self, table, place, known):
        """'known' reaches 'place' too: what stays of what it had. True if that changed"""
        old = table.get(place)
        if old is None:
            table[place] = dict(known)
            return True
        kept = {register: value for register, value in old.items() if known.get(register) == value}
        if len(kept) == len(old):
            return False
        table[place] = kept
        return True

    def step(self, statement, known, temps):
        """'known' after a statement"""
        if isinstance(statement, ir.SetTemp):
            value = constant(statement.value, known, temps)
            if isinstance(value, ir.Const):
                temps[statement.temp.name] = value
            else:
                temps.pop(statement.temp.name, None)
        elif isinstance(statement, ir.SetReg):
            value = constant(statement.value, known, temps)
            if isinstance(value, ir.Const) and value.bits == 32 and statement.index not in STACK_POINTERS:
                known[statement.index] = value
            else:
                known.pop(statement.index, None)
        elif isinstance(statement, (ir.Call, ir.Effect)):
            if isinstance(statement, ir.Call):
                written = self.flow.call_effect(statement)[1]
            else:
                written = self.flow.effect(statement)[1]
            for variable in written:
                if variable[0] == "r":
                    known.pop(variable[1], None)

    def follow(self, entry):
        """Follows one function from what it starts with; the functions that start with less than before"""
        function = self.built[entry]
        changed = set()

        def goes_to(target, known):
            if target in self.built and self.meet(self.starts, target, known):
                changed.add(target)
        self.meet(self.before, (entry, function.entry), self.starts[entry])
        # (from the first block each time: a function is short, and what a block starts with only shrinks)
        work, seen = [function.entry], set()
        while work:
            label = work.pop()
            seen.add(label)
            block = function.blocks[label]
            known, temps = dict(self.before[entry, label]), {}
            for statement in block.statements:
                if isinstance(statement, ir.Call):
                    for target in self.flow.call_targets(statement):
                        goes_to(target, known)
                self.step(statement, known, temps)
            if isinstance(block.end, ir.TailCall):
                goes_to(block.end.target & 0xFFFFFF, known)
            for successor in block.successors():
                if self.meet(self.before, (entry, successor), known) or successor not in seen:
                    if successor not in work:
                        work.append(successor)
        return changed

    def solve(self):
        work = list(self.starts)
        while work:
            entry = work.pop()
            work += [other for other in self.follow(entry) if other not in work]

    def rewrite(self):
        """The reads of the registers known, as constants. How many functions, and parameters' reads, changed"""
        functions = reads = 0
        for entry, function in self.built.items():
            if entry not in self.starts:
                continue    # (nothing seen to reach it: it stays as it is)
            found = 0
            for label, block in function.blocks.items():
                if (entry, label) not in self.before:
                    continue
                known, temps = dict(self.before[entry, label]), {}

                def change(node, known=known):
                    nonlocal found
                    if isinstance(node, ir.Reg) and node.index in known:
                        found += 1
                        return known[node.index]
                    return None
                for statement in [*block.statements, block.end]:
                    before = found
                    ir.map_statement(statement, change)
                    if found != before:
                        ir.map_statement(statement, expressions.simplify_node)
                    if statement is not block.end:
                        self.step(statement, known, temps)
            functions += bool(found)
            reads += found
        return functions, reads


def settle(flow, built, open_entries):
    """Writes the constants into 'built'; the flow has to be solved again. (functions changed, reads changed)"""
    constants = Constants(flow, built, open_entries)
    constants.solve()
    return constants.rewrite()
