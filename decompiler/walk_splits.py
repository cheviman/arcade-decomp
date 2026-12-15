"""
Name:        walk_splits.py
Description: the walk of a register over tables of the program's data that lie back to back, cut into one walk per
             table
Version:     0.1.0
Created:     10-12-2026
Modified:    10-12-2026
Author:      Sebastian Toyos

Some tables of the program's data lie back to back (each one ends where the next starts) and one function walks all
of them with one register W: W is set to the first table's start, moves on by constants (W = W + c), reads through W
(loads at W or W + c), and crosses from one table into the next. The C wants each table's part of the walk as a
variable of its own, typed by its table. The module proves where W crosses into each next table, by following W's
value through the function, and puts the next table's start into W there as a constant, so that each part is a web
of its own (the walks' values are the same: the proof says so).

split() finds W (the one register a SetReg sets to the first table's start), the loops of the function's graph, and
follows W in reverse post-order from the entry block, keeping W's value and the current table at each block's start.
A block that is no loop's is walked statement by statement: a W += c onto the next table's start becomes that start
as a constant, a read at W or W + c must lie in the current table and at a member's width (a read over members that
are each one byte wide is put together low byte first), and any other use of W stops the decompile. A loop that
mentions W is either a count of rounds (the latch's counter: the latch alone is walked N times, W moving only there)
or a closing (the head alone, walked until its condition says to leave); both check their reads against the current
table; a closing loop's steps from member to member become one over the record (fold_steps). At the end the last table
must have been reached.
"""
from v60 import ir


def rewrite(functions, names, signatures, splits, read):
    """Rewrites the functions 'splits' names ('functions': entry -> Function; 'names': entry -> name; 'signatures':
    entry -> Signature with .params and .results, sets of ("r", index); 'splits': function name -> the tables in
    order, each (name, start, end, size, members): its first address, the address past it (the next one's start), the
    size of a record or element in bytes, {offset in the record: width in bytes} of its members; 'read'(address,
    bits): the program's value there, little-endian)."""
    for entry, function in functions.items():
        tables = splits.get(names.get(entry))
        if tables is None:
            continue
        split(function, names[entry], signatures, tables, read)


def split(function, name, signatures, tables, read):
    """Cuts the walk of the register that walks 'tables' in 'function' into one walk per table."""
    def refuse(text):
        raise SystemExit(f"TABLE_WALK_SPLITS: {name}: {text}")

    state = {"current": 0}

    # ---- the register the walk is on ----
    first = tables[0]
    walkers = []
    for label, block in function.blocks.items():
        for index, statement in enumerate(block.statements):
            if isinstance(statement, ir.SetReg) and isinstance(statement.value, ir.Const) \
                    and statement.value.value == first[1]:
                walkers.append((label, index, statement.index))
    if len(walkers) != 1:
        refuse(f"no register is set to {first[0]}' start")
    start_label, start_index, W = walkers[0]

    # ---- predecessors, dominators, loops ----
    labels = list(function.blocks)
    entry = labels[0]
    preds = {label: [] for label in labels}
    for label in labels:
        for successor in function.blocks[label].successors():
            if successor in preds:
                preds[successor].append(label)
    dom = {label: set(labels) for label in labels}
    dom[entry] = {entry}
    changed = True
    while changed:
        changed = False
        for label in labels:
            if label == entry:
                continue
            inside = set.intersection(*[dom[pred] for pred in preds[label]]) if preds[label] else set()
            new = inside | {label}
            if new != dom[label]:
                dom[label] = new
                changed = True
    back = set()
    for label in labels:
        for successor in function.blocks[label].successors():
            if successor in dom[label]:
                back.add((label, successor))
    loops = {}
    for _latch, head in back:
        if head in loops:
            continue
        latches = [latch for latch, target in back if target == head]
        body = {head}
        pending = list(latches)
        while pending:
            block = pending.pop()
            if block in body:
                continue
            body.add(block)
            pending.extend(pred for pred in preds[block] if pred not in body)
        loops[head] = (body, latches)

    # ---- reverse post-order from the entry ----
    order = []
    seen = set()
    stack = [(entry, False)]
    while stack:
        label, finished = stack.pop()
        if finished:
            order.append(label)
            continue
        if label in seen:
            continue
        seen.add(label)
        stack.append((label, True))
        for successor in reversed(function.blocks[label].successors()):
            if successor in function.blocks and successor not in seen:
                stack.append((successor, False))
    order.reverse()

    # ---- reading and mentioning W ----
    def mentions(expression):
        return any(isinstance(node, ir.Reg) and node.index == W for node in ir.walk(expression))

    def block_mentions(block):
        for statement in block.statements:
            if isinstance(statement, ir.SetReg) and statement.index == W:
                return True
            for expression in ir.statement_expressions(statement):
                if mentions(expression):
                    return True
        for expression in ir.statement_expressions(block.end):
            if mentions(expression):
                return True
        return False

    def address_offset(node):
        """The constant c of an address W or W + c, else None."""
        if isinstance(node, ir.Reg) and node.index == W:
            return 0
        if isinstance(node, ir.Op) and node.name == "add" and len(node.args) == 2:
            left, right = node.args
            if isinstance(left, ir.Reg) and left.index == W and isinstance(right, ir.Const):
                return right.value
            if isinstance(right, ir.Reg) and right.index == W and isinstance(left, ir.Const):
                return left.value
        return None

    def scan(expression):
        """(the Loads at W or W + c with their c, the Reg(W) outside them)."""
        loads, others = [], []

        def visit(node):
            if isinstance(node, ir.Load):
                c = address_offset(node.address)
                if c is not None:
                    loads.append((node, c))
                    return
            if isinstance(node, ir.Reg) and node.index == W:
                others.append(node)
                return
            for child in ir.children(node):
                visit(child)
        visit(expression)
        return loads, others

    def check_crossing(value, origin):
        for number in range(state["current"] + 1, len(tables)):
            table_name, table_start, table_end = tables[number][0], tables[number][1], tables[number][2]
            if table_start <= value < table_end and value != table_start:
                refuse(f"R{W} crosses into {table_name} at {value:X}, not at its start")

    def check_read(load, c, value, head):
        """Rule 6: checks the read and returns the expression that replaces it, or None."""
        table_name, table_start, table_end, size, members = tables[state["current"]]
        address = value + c
        width = load.bits // 8
        if address < table_start:
            refuse(f"R{W} reads {address:X}, before {table_name}' start")
        if address + width > table_end:
            if head is not None:
                refuse(f"R{W}'s loop at {head:X} reads past {table_name}' end")
            refuse(f"R{W} reads {address:X}, past {table_name}' end")
        offset = (address - table_start) % size
        if members.get(offset) == width:
            return None
        if all(members.get(offset + step) == 1 for step in range(width)):
            parts = []
            for step in range(width):
                if step == 0:
                    place = load.address
                else:
                    place = ir.Op("add", (ir.Reg(W), ir.Const(c + step, 32)), 32)
                part = ir.Op("zext", (ir.Load(place, 8),), load.bits)
                if step:
                    part = ir.Op("shl", (part, ir.Const(8 * step, 8)), load.bits)
                parts.append(part)
            return ir.Op("or", tuple(parts), load.bits)
        refuse(f"R{W} reads {width} bytes at {table_name}' offset {offset}, no member's width")

    def replace_in(statement, load, replacement):
        def change(node):
            return replacement if node is load else None
        ir.map_statement(statement, change)

    def check_call(statement, origin):
        if not isinstance(statement, ir.Call):
            return
        signature = signatures.get(statement.target) if statement.target is not None else None
        if signature is None:
            refuse(f"R{W} may be written by the call at {origin:X}")
        if ("r", W) in signature.results:
            refuse(f"R{W} is written by the call at {origin:X}")
        if ("r", W) in signature.params:
            refuse(f"R{W} is passed to the call at {origin:X}")

    def walk_statements(statements, value, in_loop, head):
        for statement in statements:
            origin = getattr(statement, "origin", None)
            check_call(statement, origin)
            if isinstance(statement, ir.SetReg) and statement.index == W:
                moved = statement.value
                if isinstance(moved, ir.Op) and moved.name == "add" and moved.bits == 32 \
                        and len(moved.args) == 2 and isinstance(moved.args[0], ir.Reg) \
                        and moved.args[0].index == W and isinstance(moved.args[1], ir.Const):
                    value = value + moved.args[1].value
                    if not in_loop and state["current"] + 1 < len(tables) \
                            and value == tables[state["current"] + 1][1]:
                        statement.value = ir.Const(value)
                        state["current"] += 1
                    else:
                        check_crossing(value, origin)
                    continue
                refuse(f"R{W} is used otherwise at {origin:X}")
            loads, others = [], []
            for expression in ir.statement_expressions(statement):
                found, loose = scan(expression)
                loads.extend(found)
                others.extend(loose)
            if others:
                if isinstance(statement, ir.Store):
                    refuse(f"R{W} writes into {tables[state['current']][0]} at {origin:X}")
                refuse(f"R{W} is used otherwise at {origin:X}")
            for load, c in loads:
                replacement = check_read(load, c, value, head)
                if replacement is not None:
                    replace_in(statement, load, replacement)
        return value

    def walk_end(block, value, head=None):
        end = block.end
        loads, others = [], []
        for expression in ir.statement_expressions(end):
            found, loose = scan(expression)
            loads.extend(found)
            others.extend(loose)
        origin = getattr(end, "origin", None)
        if others:
            refuse(f"R{W} is used otherwise at {origin:X}")
        pairs = []
        for load, c in loads:
            replacement = check_read(load, c, value, head)
            if replacement is not None:
                pairs.append((load, replacement))
        if pairs:
            if not isinstance(end, ir.Branch):
                refuse(f"R{W} is used otherwise at {origin:X}")

            def change(node):
                for load, replacement in pairs:
                    if node is load:
                        return replacement
                return None
            end.condition = ir.rebuild(end.condition, change)
        return value

    def evaluate(node, value, head):
        """Rule 8: the value of a condition, or a refusal."""
        if isinstance(node, ir.Const):
            return node.value, node.bits
        if isinstance(node, ir.Load):
            c = address_offset(node.address)
            if c is None:
                refuse(f"R{W}'s loop at {head:X} tests what it cannot work out")
            return read(value + c, node.bits), node.bits
        if isinstance(node, ir.Op):
            name, bits = node.name, node.bits
            if name in ("zext", "trunc", "fits"):
                inside, _ = evaluate(node.args[0], value, head)
                return inside & ir.MASKS[bits], bits
            if name == "sext":
                inside, width = evaluate(node.args[0], value, head)
                inside &= ir.MASKS[width]
                if inside >> (width - 1) & 1:
                    inside |= ir.MASKS[bits] ^ ir.MASKS[width]
                return inside & ir.MASKS[bits], bits
            if name in ("or", "and", "add", "sub", "shl", "shr"):
                left, _ = evaluate(node.args[0], value, head)
                right, _ = evaluate(node.args[1], value, head)
                result = {"or": left | right, "and": left & right, "add": left + right, "sub": left - right,
                          "shl": left << right, "shr": left >> right}[name]
                return result & ir.MASKS[bits], bits
            if name in ("eq", "ne"):
                left, _ = evaluate(node.args[0], value, head)
                right, _ = evaluate(node.args[1], value, head)
                return int((left == right) == (name == "eq")), 1
            if name in ("lt", "le", "gt", "ge"):
                left, width = evaluate(node.args[0], value, head)
                right, _ = evaluate(node.args[1], value, head)
                left, right = left & ir.MASKS[width], right & ir.MASKS[width]
                if left >> (width - 1) & 1:
                    left -= 1 << width
                if right >> (width - 1) & 1:
                    right -= 1 << width
                return int({"lt": left < right, "le": left <= right, "gt": left > right,
                            "ge": left >= right}[name]), 1
            if name in ("ult", "ule", "ugt", "uge"):
                left, _ = evaluate(node.args[0], value, head)
                right, _ = evaluate(node.args[1], value, head)
                return int({"ult": left < right, "ule": left <= right, "ugt": left > right,
                            "uge": left >= right}[name]), 1
        refuse(f"R{W}'s loop at {head:X} tests what it cannot work out")

    def count_of(head, body):
        """Rule 7's counted loop: (the latch, the rounds); None where the latch's end is no count's test (one latch
        whose Branch tests a register against 0 for the head and leaves the loop otherwise); a refusal where it is
        one but the count is not known."""
        latches = loops[head][1]
        if len(latches) != 1:
            return None
        latch = latches[0]
        end = function.blocks[latch].end
        if not isinstance(end, ir.Branch) or end.target != head or end.otherwise in body:
            return None
        condition = end.condition
        if not (isinstance(condition, ir.Op) and condition.name == "ne" and len(condition.args) == 2
                and isinstance(condition.args[0], ir.Reg) and isinstance(condition.args[1], ir.Const)
                and condition.args[1].value == 0):
            return None
        counter = condition.args[0].index
        unknown = f"R{W}'s loop at {head:X} runs a count it does not know"    # (a count, from here on)
        for block in body:
            if block == latch:
                continue
            for successor in function.blocks[block].successors():
                if successor not in body:
                    refuse(unknown)
        def writes_counter(statement):
            signature = signatures.get(statement.target) if isinstance(statement, ir.Call) else None
            return signature is not None and ("r", counter) in signature.results

        moves = 0
        for block in body:
            for statement in function.blocks[block].statements:
                if writes_counter(statement):
                    refuse(unknown)
                if not (isinstance(statement, ir.SetReg) and statement.index == counter):
                    continue
                if block != latch:
                    refuse(unknown)
                moved = statement.value
                if not (isinstance(moved, ir.Op) and moved.name == "sub" and len(moved.args) == 2
                        and isinstance(moved.args[0], ir.Reg) and moved.args[0].index == counter
                        and isinstance(moved.args[1], ir.Const) and moved.args[1].value == 1):
                    refuse(unknown)
                moves += 1
        if moves != 1:
            refuse(unknown)
        block, seen = head, {head}
        while True:
            outside = [pred for pred in preds[block] if pred not in body]
            if len(outside) != 1 or outside[0] in seen:
                refuse(unknown)
            candidate = outside[0]
            seen.add(candidate)
            for statement in reversed(function.blocks[candidate].statements):
                if writes_counter(statement):
                    refuse(unknown)
                if isinstance(statement, ir.SetReg) and statement.index == counter:
                    if isinstance(statement.value, ir.Const) and statement.value.value >= 1:
                        return latch, statement.value.value
                    refuse(unknown)
            block = candidate

    def fold_steps(block):
        """The moves of W inside a round of a closing loop (a record's members read by "[W+]", one step each) as one
        at the round's last, the reads before it at their place from the round's start: W stays on the record's first
        byte while the round reads it."""
        moves = [index for index, statement in enumerate(block.statements)
                 if isinstance(statement, ir.SetReg) and statement.index == W]
        if len(moves) < 2:
            return

        def moved_on(node):
            c = address_offset(node.address) if isinstance(node, ir.Load) else None
            if c is None or not moved:
                return None
            return ir.Load(ir.Op("add", (ir.Reg(W), ir.Const(c + moved)), 32), node.bits)

        moved, kept = 0, []
        for index, statement in enumerate(block.statements[:moves[-1] + 1]):
            if index in moves:
                moved += statement.value.args[1].value
                if index != moves[-1]:
                    continue
                statement.value = ir.Op("add", (ir.Reg(W), ir.Const(moved)), 32)
            else:
                ir.map_statement(statement, moved_on)
            kept.append(statement)
        block.statements[:moves[-1] + 1] = kept

    def check_no_move(block, head):
        for statement in block.statements:
            check_call(statement, getattr(statement, "origin", None))
            if isinstance(statement, ir.SetReg) and statement.index == W:
                refuse(f"R{W} moves in the loop at {head:X} outside the block that ends it")
            for expression in ir.statement_expressions(statement):
                if mentions(expression):
                    refuse(f"R{W} moves in the loop at {head:X} outside the block that ends it")
        for expression in ir.statement_expressions(block.end):
            if mentions(expression):
                refuse(f"R{W} moves in the loop at {head:X} outside the block that ends it")

    def walk_loop(head, value):
        """Rule 7: (the block the exit edge leaves from, W's value there)."""
        body, latches = loops[head]
        if len(latches) == 1:
            counted = count_of(head, body)
            if counted is not None:
                latch, rounds = counted
                for block in body:
                    if block != latch:
                        check_no_move(function.blocks[block], head)
                for _round in range(rounds):
                    value = walk_statements(function.blocks[latch].statements, value, True, head)
                return latch, value
        end = function.blocks[head].end
        if body == {head} and isinstance(end, ir.Branch) and (end.target == head or end.otherwise == head):
            limit = tables[state["current"]][2] - tables[state["current"]][1]
            rounds = 0
            while True:
                value = walk_statements(function.blocks[head].statements, value, True, head)
                walk_end(function.blocks[head], value, head)
                taken, _ = evaluate(end.condition, value, head)
                if (end.target if taken else end.otherwise) != head:
                    fold_steps(function.blocks[head])
                    return head, value
                rounds += 1
                if rounds > limit:
                    refuse(f"R{W}'s loop at {head:X} reads past {tables[state['current']][0]}' end")
        refuse(f"R{W}'s loop at {head:X} is no walk of a count or of a closing")

    # ---- rule 3: follow W in reverse post-order ----
    end_value = {}
    done = set()
    for label in order:
        if label in done:
            continue
        known = [end_value[pred] for pred in preds[label]
                 if (pred, label) not in back and end_value.get(pred) is not None]
        if len(set(known)) > 1:
            refuse(f"R{W} has two values where {label:X} starts")
        if label == start_label:
            value = first[1]
        elif known:
            value = known[0]
        else:
            end_value[label] = None
            continue
        if label == start_label:
            statements = function.blocks[label].statements[start_index + 1:]
        else:
            statements = function.blocks[label].statements
            if state["current"] + 1 < len(tables) and value == tables[state["current"] + 1][1]:
                if len(preds[label]) != 1:
                    refuse(f"R{W} has two values where {label:X} starts")
                origin = getattr(statements[0], "origin", None) if statements else label
                inserted = ir.SetReg(W, ir.Const(value))
                inserted.origin = origin
                statements.insert(0, inserted)
                statements = statements[1:]
                state["current"] += 1
        if label in loops and any(block_mentions(function.blocks[member]) for member in loops[label][0]):
            leaving, exit_value = walk_loop(label, value)
            for member in loops[label][0]:
                done.add(member)
                end_value[member] = None
            end_value[leaving] = exit_value
            continue
        value = walk_statements(statements, value, False, None)
        walk_end(function.blocks[label], value)
        end_value[label] = value

    # ---- rule 9 ----
    if state["current"] != len(tables) - 1:
        refuse(f"R{W} never reaches {tables[-1][0]}")
