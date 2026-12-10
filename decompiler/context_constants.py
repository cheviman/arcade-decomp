"""The places of the board a context register holds (memory.CONTEXT_CONSTANTS): where every way to a read of the
register's global variable brings it one number, an address of the board's (a device's, an area's), the read is that
number. OutRunners' network check sets R12 to 0x800000, the link board, and it and the functions it calls reach the
board's memory and registers as displacements from it (2[R12], 1002[R12]): read as the number, each place is the
board's as the rest of the game reaches it (link->bytes[LINK_MACHINE_NUMBER], LINK_BOARD_FLAGS).

What the C does with the register, not what the original does: where the register is a global variable of the C
(signatures.GLOBAL_USERS), a call changes it only where the function it goes to writes the global (a definition of
it that reaches the function's end or a call that reads it, which variables.py makes the global's), or calls one that
does, or hands it back as a C result; a function where it is a register like the rest changes it only as a C result.
(The original's wait_for_frame may change R12 through unpack_queued_step, where R12 is a register like the rest: the
C's network check reads the global as network_check left it, and so does this.)

Forward over each function, the register holds a known number or not: a definition that works it out from numbers
and the register itself gives it one, any other takes it away; a call that changes it leaves what every way back of
the function it goes to leaves (nothing known for one through a slot), an effect that may write it (an interrupt
that runs there) nothing. A function starts with the value every call of it passes, where the C has all of its
calls (not the code table's, the tasks', the interrupts': 'opened'); its ways back leave what they hold. Both are
worked out again until nothing changes, from nothing known. Then each read of the global inside a function where
it holds a number of the board's becomes that number (a write of it stays: other code may read the global; a read
of a variable of the function's own that variables.py makes of the register stays, as the function's), and a sum of
it and a displacement is the place itself. A variable of the function's own that this leaves one place of the board
is that place where it is read (spread). decompile.py writes the functions it changes again, from their folded
code, so that the writer's pointers and places start from the number."""
from v60 import ir

from . import memory

UNKNOWN = "unknown"     # (no one number: a value the code works out, or two that meet)


def meet(a, b):
    """What two ways bring together: None is a way not seen yet."""
    if a is None:
        return b
    if b is None or a == b:
        return a
    return UNKNOWN


def evaluate(node, register, value):
    """The number 'node' is with the register holding 'value', or None."""
    if isinstance(node, ir.Const):
        return node.value & 0xFFFFFFFF
    if isinstance(node, ir.Reg) and node.index == register and node.bits == 32:
        return value if isinstance(value, int) else None
    if isinstance(node, ir.Op) and node.name in ("add", "sub") and node.bits == 32:
        left, right = (evaluate(arg, register, value) for arg in node.args)
        if left is None or right is None:
            return None
        return (left + right if node.name == "add" else left - right) & 0xFFFFFFFF
    return None


def statements(function):
    for block in function.blocks.values():
        for statement in block.statements + ([block.end] if block.end is not None else []):
            yield statement


class Values:
    """The numbers 'register' holds through every function of 'writers' (emit.FunctionWriter), as the C has it.
    'meet' and 'unknown' are what two ways bring together and what a way that leaves no number known brings (a kind
    of its own may change them: device_places.GlobalPlaces)."""
    meet = staticmethod(meet)
    unknown = UNKNOWN

    def __init__(self, emitter, writers, opened, register):
        self.emitter, self.writers, self.register = emitter, writers, register
        self.opened = set(opened)
        self.entry_value, self.exit, self.passed, self.before = {}, {}, {}, {}
        self.callers, self.callees = {}, {}
        for entry, writer in writers.items():
            for statement in statements(writer.function):
                if isinstance(statement, (ir.Call, ir.TailCall)):
                    target = self.target(writer, statement)
                    if target is not None:
                        self.callers.setdefault(target, []).append((entry, statement))
                        self.callees.setdefault(entry, set()).add(target)
        # the functions a call of which changes the register in C
        self.changing = set()
        for entry, writer in writers.items():
            if ("r", register) in writer.results:
                self.changing.add(entry)
            elif register in writer.context and any(self.global_write(writer, statement)
                                                    for statement in statements(writer.function)):
                self.changing.add(entry)
        grown = True
        while grown:
            grown = False
            for entry, writer in writers.items():
                if entry not in self.changing and register in writer.context \
                        and self.callees.get(entry, set()) & self.changing:
                    self.changing.add(entry)
                    grown = True

    def target(self, writer, statement):
        """The function a call or tail call goes to, or None (through a slot, a table)."""
        if isinstance(statement, ir.Call) and statement.slot is not None or statement.target is None:
            return None
        found = self.emitter.resolve(statement.target & 0xFFFFFF, getattr(statement, "entry", None))[0]
        return found if found in self.writers else None

    def global_write(self, writer, statement):
        """True where 'statement' writes the register's global variable (a web named after it) in 'writer'."""
        if not isinstance(statement, ir.SetReg) or statement.index != self.register:
            return False
        if self.register not in writer.scratch_context:
            return True
        name = writer.vars.def_name(statement, self.register)
        return name is None or name == self.emitter.context_name(self.register)

    def global_read(self, writer, node):
        """True where register node 'node' reads the register's global variable in 'writer': a read of a variable
        of the function's own (a parameter, a local variables.py makes of the web) stays, its definitions give it
        the number already."""
        if self.register not in writer.context:
            return False    # (a register like the rest here, signatures.own_scratch: its variables are the function's)
        if self.register not in writer.scratch_context:
            return True
        name = writer.vars.use_name(node)
        return name is None or name == self.emitter.context_name(self.register)

    def after_call(self, writer, statement, value):
        """The register after a call (or a tail call's way back), as the C has it."""
        target = self.target(writer, statement)
        if target is None:
            # (through a slot: code that may write the global, where the register is one)
            return UNKNOWN if self.register in writer.context else value
        if target not in self.changing:
            return value
        return self.exit.get(target)    # (None: not known yet)

    def step(self, writer, statement, value):
        if isinstance(statement, ir.SetReg) and statement.index == self.register:
            number = evaluate(statement.value, self.register, value)
            return number if number is not None else UNKNOWN
        if isinstance(statement, ir.Call):
            return self.after_call(writer, statement, value)
        if isinstance(statement, ir.Effect) and self.register in writer.vars.statement_defs(statement):
            return UNKNOWN
        return value

    def start(self, entry):
        if entry in self.opened or not self.callers.get(entry):
            return UNKNOWN
        found = None
        for caller, statement in self.callers[entry]:
            found = self.meet(found, self.passed.get((caller, id(statement))))
        return found

    def run(self, entry):
        """One pass over the function. True where a value a call passes or the way back's changed."""
        writer = self.writers[entry]
        function = writer.function
        before = {function.entry: self.start(entry)}
        pending, seen = [function.entry], set()
        passed, left = {}, None
        while pending:
            label = pending.pop()
            value = before[label]
            block = function.blocks[label]
            for statement in block.statements + ([block.end] if block.end is not None else []):
                if isinstance(statement, (ir.Call, ir.TailCall)):
                    passed[id(statement)] = value
                if statement is not block.end:
                    value = self.step(writer, statement, value)
            if isinstance(block.end, ir.Return):
                left = self.meet(left, value)
            elif isinstance(block.end, ir.TailCall):
                left = self.meet(left, self.after_call(writer, block.end, value))
            elif isinstance(block.end, (ir.InterruptReturn, ir.ComputedJump)):
                left = self.meet(left, self.unknown)
            for successor in block.successors():
                new = self.meet(before.get(successor), value)
                if successor not in seen or new != before[successor]:
                    before[successor] = new
                    seen.add(successor)
                    pending.append(successor)
        self.before[entry] = before
        changed = left != self.exit.get(entry)
        self.exit[entry] = left
        for key, value in passed.items():
            if self.passed.get((entry, key)) != value:
                self.passed[(entry, key)] = value
                changed = True
        return changed

    def fold(self, entry):
        """Each read of the register where it holds a number of the board's becomes that number; an access of a
        device through it (pointers.py's "io" field) is one at that constant place. Returns how many reads."""
        writer = self.writers[entry]
        function, count = writer.function, 0
        for label, value in self.before.get(entry, {}).items():
            block = function.blocks[label]
            for statement in block.statements + ([block.end] if block.end is not None else []):
                if isinstance(value, int) and board_place(value):
                    number, reads = value, []

                    def change(node):
                        if isinstance(node, ir.Reg) and node.index == self.register and node.bits == 32 \
                                and self.global_read(writer, node):
                            reads.append(node)
                            return ir.Const(number, 32)
                        if reads and isinstance(node, ir.Op) and node.name in ("add", "sub") and node.bits == 32 \
                                and all(isinstance(arg, ir.Const) for arg in node.args):
                            # (the number and a displacement from it: the place itself, rebuild goes bottom-up)
                            return ir.Const(evaluate(node, self.register, None), 32)
                        return None
                    old = statement.address if isinstance(statement, ir.Store) else None
                    ir.map_statement(statement, change)
                    if reads and isinstance(statement, ir.Store) and statement.address is not old:
                        writer.fields.pop(id(statement), None)    # (the access is at a constant place now)
                    count += len(reads)
                if statement is not block.end:
                    value = self.step(writer, statement, value)
        return count + spread(writer) if count else 0


def spread(writer, bits=32, place=None):
    """A variable of the function's own that the fold leaves one place of the board (its only definition one of the
    number, board_answer = 0x10u + r12): its reads are that place, and the definition goes. Only where each read has
    that definition alone and nothing else (a call, a way back) takes the variable. Returns how many reads. 'bits'
    and 'place' (a test of the number; board_place by default) for another program's (the sound program's
    registers, decompile_sound.py)."""
    place = place or board_place
    function, vars_, count = writer.function, writer.vars, 0
    reads = {}      # definition -> [register nodes that read it]
    for statement in statements(function):
        for expression in ir.statement_expressions(statement):
            for node in ir.walk(expression):
                if isinstance(node, ir.Reg):
                    for definition in vars_.uses.get(id(node), ()):
                        reads.setdefault(definition, []).append(node)
    implicit = set()
    for definitions in vars_.implicit.values():
        implicit |= set(definitions)
    for block in function.blocks.values():
        for statement in list(block.statements):
            if not isinstance(statement, ir.SetReg) or not isinstance(statement.value, ir.Const) \
                    or statement.index in writer.context or not place(statement.value.value):
                continue
            definition = vars_.defined.get((id(statement), statement.index))
            nodes = reads.get(definition, [])
            if definition is None or definition in implicit or not nodes \
                    or any(node.bits != bits or set(vars_.uses.get(id(node), ())) != {definition} for node in nodes):
                continue
            number, found = statement.value.value, {id(node) for node in nodes}

            def change(node):
                if isinstance(node, ir.Reg) and id(node) in found:
                    return ir.Const(number, bits)
                if isinstance(node, ir.Op) and node.name in ("add", "sub") and node.bits == bits \
                        and all(isinstance(arg, ir.Const) for arg in node.args):
                    return ir.Const(evaluate(node, None, None), bits)
                return None
            for other in statements(function):
                old = other.address if isinstance(other, ir.Store) else None
                ir.map_statement(other, change)
                if isinstance(other, ir.Store) and other.address is not old:
                    writer.fields.pop(id(other), None)
            block.statements.remove(statement)
            count += len(nodes)
    return count


def board_place(value):
    """True where 'value' is an address of one of the board's devices or areas."""
    return any(start <= value < start + size for start, size, _name in memory.DEVICES) \
        or memory.hardware_area(value) in memory.BOARD_AREAS


def fold(emitter, writers, opened):
    """Folds the reads of each register of memory.CONTEXT_CONSTANTS where it holds one number of the board's.
    Returns the functions it changed."""
    changed = set()
    for register in sorted(memory.CONTEXT_CONSTANTS):
        if register not in emitter.context:
            raise SystemExit(f"CONTEXT_CONSTANTS: R{register} is no register the whole program shares")
        values = Values(emitter, writers, opened, register)
        for _ in range(1000):
            if not any([values.run(entry) for entry in writers]):
                break
        else:
            raise SystemExit(f"CONTEXT_CONSTANTS: R{register}'s values do not settle")
        changed |= {entry for entry in writers if values.fold(entry)}
    return changed
