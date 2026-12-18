"""
Name:        closed_nexts.py
Description: the walk of a record's values closed by 0, as the walk the game's loader makes of the records that
             follow each other
Version:     0.1.0
Created:     08-12-2026
Modified:    08-12-2026
Author:      Sebastian Toyos

A record kind of the program's data is a cell (a halfword) followed by values (bytes) closed by 0; one record
follows another. Native records of the kind have a member NEXT (a pointer the loader makes to the record that
follows). A function walks the records with one register R: at a loop head H it reads the record's first members
through R, moves R on to the values (R = R + V), then reads the values one by one (a load of W bytes at R, then
R = R + W), and when the value just read is 0 it goes back to H, where R is now the record that follows.

rewrite() proves that shape and rewrites it so that R keeps the record, a free register X walks the values, the
way back sets R = R's NEXT, and the head's test of the first member for none reads it through R (the native
record's member is a pointer, NULL for none).
"""
from v60 import ir

from .function import Block


def rewrite(functions, names, signatures, walks):
    """Rewrites the functions 'walks' names ('functions': entry -> Function; 'names': entry -> name; 'signatures':
    entry -> Signature with .params and .results, sets of ("r", index); 'walks': function name -> (kind, V, W, NEXT,
    R): the values' offset in the record, their width in bytes, the name of the member the loader makes, the index
    of the register that walks them, the function's parameter that points at a record)."""
    for entry, function in functions.items():
        name = names[entry]
        if name not in walks:
            continue
        kind, offset, width, member, walker = walks[name]
        walk(function, name, signatures[entry], offset, width, member, walker)


def mentions(statement, index):
    """True when 'statement' reads or writes register 'index'."""
    if isinstance(statement, ir.SetReg) and statement.index == index:
        return True
    return any(isinstance(node, ir.Reg) and node.index == index
               for expression in ir.statement_expressions(statement) for node in ir.walk(expression))


def end_mentions(end, index):
    """True when a block's end reads or writes register 'index'."""
    if isinstance(end, ir.Branch):
        return any(isinstance(node, ir.Reg) and node.index == index for node in ir.walk(end.condition))
    if isinstance(end, ir.Switch):
        return any(isinstance(node, ir.Reg) and node.index == index for node in ir.walk(end.address))
    return False


def record_read(node, index, offset):
    """True when 'node' is Reg(index) or Op("add", (Reg(index), Const(k)), 32) with k + bits // 8 <= offset."""
    if isinstance(node, ir.Reg) and node.index == index:
        return True
    return isinstance(node, ir.Op) and node.name == "add" and len(node.args) == 2 \
        and isinstance(node.args[0], ir.Reg) and node.args[0].index == index \
        and isinstance(node.args[1], ir.Const) and node.args[1].value + node.bits // 8 <= offset


def head_read(statement, index, offset):
    """True when 'statement' reads the record's first members through 'index' and nothing else (a Load of the
    cell that ends where the values start, at Reg(index))."""
    if isinstance(statement, ir.SetReg) and statement.index == index:
        return False
    loads = [node for expression in ir.statement_expressions(statement) for node in ir.walk(expression)
             if isinstance(node, ir.Load)]
    if not loads:
        return False
    for load in loads:
        if not isinstance(load.address, ir.Reg) or load.address.index != index or load.bits != offset * 8:
            return False
    return True


def value_read(value, index, width, register):
    """True where 'value' is the value of 'width' bytes read at Reg(index) into register 'register': the load
    itself, its zero extension, or the load or-ed into the low bits of 'register'; else False."""
    bits = width * 8
    if isinstance(value, ir.Load) and value.bits == bits and value.address == ir.Reg(index):
        return True
    if isinstance(value, ir.Op) and value.name == "zext" and value.bits == 32 \
            and len(value.args) == 1 and isinstance(value.args[0], ir.Load) \
            and value.args[0].bits == bits and value.args[0].address == ir.Reg(index):
        return True
    if isinstance(value, ir.Op) and value.name == "or" and value.bits == 32 \
            and len(value.args) == 2 and isinstance(value.args[0], ir.Op) and value.args[0].name == "and" \
            and len(value.args[0].args) == 2 and value.args[0].args[0] == ir.Reg(register) \
            and isinstance(value.args[0].args[1], ir.Const) \
            and value.args[0].args[1].value & ((1 << bits) - 1) == 0 \
            and isinstance(value.args[1], ir.Op) and value.args[1].name == "zext" and value.args[1].bits == 32 \
            and len(value.args[1].args) == 1 and isinstance(value.args[1].args[0], ir.Load) \
            and value.args[1].args[0].bits == bits and value.args[1].args[0].address == ir.Reg(index):
        return True
    return False


def end_test(block, position, walker):
    """The head's end test with the first member read through R 'walker' in place of the register it was read into,
    or None: the test is (eq|ne)(trunc(Y, B), Const) of the register Y the last statement before the step 'position'
    that sets it reads the member of B bits into (value_read: at Reg(walker)), and nothing after sets Y."""
    condition = block.end.condition
    if not (isinstance(condition, ir.Op) and condition.name in ("eq", "ne") and len(condition.args) == 2
            and isinstance(condition.args[1], ir.Const) and isinstance(condition.args[0], ir.Op)
            and condition.args[0].name == "trunc" and isinstance(condition.args[0].args[0], ir.Reg)):
        return None
    tested, bits = condition.args[0].args[0].index, condition.args[0].bits
    sets = [number for number, statement in enumerate(block.statements)
            if isinstance(statement, ir.SetReg) and statement.index == tested]
    if not sets or sets[-1] > position or not value_read(block.statements[sets[-1]].value, walker, bits // 8, tested):
        return None
    return ir.op(condition.name, (ir.Load(ir.Reg(walker), bits), condition.args[1]), condition.bits)


def walk(function, name, signature, offset, width, member, walker):
    """Rewrites the walk of the records of the kind 'member' points at, as 'name' makes them."""
    def refuse(text):
        raise SystemExit(f"CLOSED_RECORD_WALKS: {name}: {text}")

    # 1. the step
    steps = []
    for label, block in function.blocks.items():
        for number, statement in enumerate(block.statements):
            if not isinstance(statement, ir.SetReg) or statement.index != walker \
                    or statement.value != ir.op("add", (ir.Reg(walker), ir.Const(offset, 32)), 32):
                continue
            before = block.statements[:number]
            reads = [earlier for earlier in before if mentions(earlier, walker)]
            if reads and not all(head_read(earlier, walker, offset) for earlier in reads):
                continue
            steps.append((label, statement))
    if len(steps) != 1:
        refuse(f"moves a register on to its values in {len(steps)} places, not one")
    head, step = steps[0]

    # 2. the head
    block = function.blocks[head]
    position = block.statements.index(step)
    for statement in block.statements[:position]:
        if isinstance(statement, ir.SetReg) and statement.index == walker:
            refuse(f"R{walker} reads its record otherwise than its first members before moving on to its values")
        for expression in ir.statement_expressions(statement):
            for node in ir.walk(expression):
                if isinstance(node, ir.Load) and not record_read(node.address, walker, offset):
                    refuse(f"R{walker} reads its record otherwise than its first members before moving on to its values")
    for statement in block.statements[position + 1:]:
        if mentions(statement, walker):
            refuse(f"R{walker} reads its record otherwise than its first members before moving on to its values")
    if not isinstance(block.end, ir.Branch) or end_mentions(block.end, walker):
        refuse(f"R{walker} reads its record otherwise than its first members before moving on to its values")

    test = end_test(block, position, walker)
    if test is None:
        refuse(f"R{walker}'s records end with no test of their first member, read through R{walker}")

    # 3. the walk
    first, second = block.end.target, block.end.otherwise
    inside = set()
    pending = [label for label in (first, second) if label != head]
    while pending:
        label = pending.pop()
        if label in inside:
            continue
        inside.add(label)
        pending.extend(label for label in function.blocks[label].successors() if label != head)
    predecessors = {}
    for label, block in function.blocks.items():
        for target in block.successors():
            predecessors.setdefault(target, []).append(label)
    back = set()
    pending = list(predecessors.get(head, ()))
    while pending:
        label = pending.pop()
        if label == head or label in back:
            continue
        back.add(label)
        pending.extend(predecessors.get(label, ()))
    walk_blocks = inside & back
    if (first in walk_blocks) == (second in walk_blocks):
        refuse(f"R{walker}'s walk leaves it another way than back to its record")
    exit_label = second if first in walk_blocks else first

    # 4. the walk's blocks
    last_read = {}
    for label in function.blocks:
        if label not in walk_blocks:
            continue
        block = function.blocks[label]
        for statement in block.statements:
            if isinstance(statement, ir.Call):
                refuse(f"a call in R{walker}'s walk")
        if isinstance(block.end, ir.TailCall):
            refuse(f"a call in R{walker}'s walk")
        for target in block.successors():
            if target != head and target not in walk_blocks:
                refuse(f"R{walker}'s walk leaves it another way than back to its record")
        statements = [statement for statement in block.statements if mentions(statement, walker)]
        if len(statements) % 2 != 0:
            refuse(f"R{walker}'s values are read otherwise than one at a time at the register, each followed by "
                   f"its step of one value")
        for number in range(0, len(statements), 2):
            read, move = statements[number], statements[number + 1]
            if not isinstance(read, ir.SetReg) or read.index == walker \
                    or not value_read(read.value, walker, width, read.index) \
                    or not isinstance(move, ir.SetReg) or move.index != walker \
                    or move.value != ir.op("add", (ir.Reg(walker), ir.Const(width, 32)), 32):
                refuse(f"R{walker}'s values are read otherwise than one at a time at the register, each followed by "
                       f"its step of one value")
            last_read[label] = (read, read.index)

    # 5. the way back
    for label in function.blocks:
        if label not in walk_blocks:
            continue
        block = function.blocks[label]
        if head not in block.successors():
            continue
        last = last_read.get(label)
        if last is None or not isinstance(block.end, ir.Branch):
            refuse(f"R{walker}'s walk goes back to its record with no test of the value it read last for 0")
        read, register = last
        bits = width * 8
        zero = ir.Const(0, bits)
        # (the value cut, or one known to fit: a register that holds the value alone, step 9 t9f's cell_bytes.py)
        if not any(block.end.target == head and block.end.condition == ir.op("eq", (value, zero), 1)
                   or block.end.otherwise == head and block.end.condition == ir.op("ne", (value, zero), 1)
                   for value in (ir.op("trunc", (ir.Reg(register),), bits), ir.Op("fits", (ir.Reg(register),), bits))):
            refuse(f"R{walker}'s walk goes back to its record with no test of the value it read last for 0")
        if any(isinstance(statement, ir.SetReg) and statement.index == register
               for statement in block.statements[block.statements.index(read) + 1:]):
            refuse(f"R{walker}'s walk goes back to its record with no test of the value it read last for 0")

    # 6. after the walk
    pending = [exit_label]
    seen = set()
    while pending:
        label = pending.pop()
        if label == head or label in seen:
            continue
        seen.add(label)
        block = function.blocks[label]
        if any(mentions(statement, walker) for statement in block.statements) or end_mentions(block.end, walker):
            refuse(f"R{walker} is read after its walk ends")
        pending.extend(label for label in block.successors() if label != head)
    if ("r", walker) in signature.results:
        refuse(f"R{walker} is a result of the function")

    # 7. the free register
    used = set()
    for block in function.blocks.values():
        for statement in block.statements:
            if isinstance(statement, ir.SetReg):
                used.add(statement.index)
            for expression in ir.statement_expressions(statement):
                for node in ir.walk(expression):
                    if isinstance(node, ir.Reg):
                        used.add(node.index)
        if isinstance(block.end, ir.Branch):
            for node in ir.walk(block.end.condition):
                if isinstance(node, ir.Reg):
                    used.add(node.index)
        elif isinstance(block.end, ir.Switch):
            for node in ir.walk(block.end.address):
                if isinstance(node, ir.Reg):
                    used.add(node.index)
    taken = set()
    for kind, index in signature.params:
        if kind == "r":
            taken.add(index)
    for kind, index in signature.results:
        if kind == "r":
            taken.add(index)
    free = None
    for index in range(1, 10):
        if index not in used and index not in taken:
            free = index
            break
    if free is None:
        refuse("no free register for the values (R1-R9 all used)")

    # the rewrite (the head's test reads the record's first member, which the C keeps a pointer of: its none is NULL
    # in the native record, so the C tests the member, not what the register holds of it)
    function.blocks[head].end.condition = test
    step.index = free
    step.value = ir.op("add", (ir.Reg(walker), ir.Const(offset, 32)), 32)
    change = lambda node: ir.Reg(free) if isinstance(node, ir.Reg) and node.index == walker else None
    for label in function.blocks:
        if label not in walk_blocks:
            continue
        for statement in function.blocks[label].statements:
            ir.map_statement(statement, change)
            if isinstance(statement, ir.SetReg) and statement.index == walker:
                statement.index = free
        ir.map_statement(function.blocks[label].end, change)
    for label in list(function.blocks):
        if label not in walk_blocks:
            continue
        block = function.blocks[label]
        if head not in block.successors():
            continue
        origin = getattr(block.end, "origin", None)
        next_label = ("next", head, label)
        statement = ir.SetReg(walker, ir.op(f"record_next:{member}", (ir.Reg(walker),), 32))
        statement.origin = origin
        made = Block(next_label, [statement], ir.Goto(head))
        made.end.origin = origin
        function.blocks[next_label] = made
        if block.end.target == head:
            block.end.target = next_label
        elif getattr(block.end, "otherwise", None) == head:
            block.end.otherwise = next_label
