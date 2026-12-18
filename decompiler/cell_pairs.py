"""
Name: cell_pairs.py
Description: A text cell handed whole (character and colour in one register) as two parameters (step 9, t9f).
Version: 1.0
Created: 17-12-2026
Author: Sebastian Toyos

memory.CELL_PAIR_PARAMETERS = {function: (cell register, colour register)}: the function takes a whole cell of the
text layer in the first register (its character in the bits below the layer's shift, its colour above), copies it into
a loop's register, stores that into cells and steps it by whole colours (test_mode_crt_test_draw_bar's + 0x200 a
column). The function takes the cell's character in the first register and its colour apart, in the second, a
parameter of its own:
- the signatures: the colour register is one more parameter of the function's (no other function reads or writes it);
- each caller hands a constant cell that only the call reads: its character goes in the first register, its colour in
  the second (test_mode_crt_test_draw_bars' 0x8001: 1 and 0x40);
- the function: the loop's copy takes the character alone (it no longer changes), and a register of its own (the last
  kept one free) the colour, which the loop's step adds to by colours (0x200 a colour: 1); each store of the copy into
  a cell stores the character or-ed with that colour shifted into place, which the text cells' rule prints as the
  layer's call (video_text(cell, column_character, column_colour)).
Exact: the character is below the shift in every caller's constant, so no step carries into it, and a store keeps the
cell's 16 bits, the colour's above them left out as the original's halfword add leaves them.
"""
from v60 import ir

from . import dataflow
from . import memory
from . import register_halves
from . import signatures

TAKEN = []    # (name, cell register, colour register, loop register, colour's own register, steps changed)
CALLS = []    # (caller's name, callee's name, constant)
WIDENED = {}    # entry -> name: the functions whose signatures took the colour register


def refuse(name, text):
    raise SystemExit(f"CELL_PAIR_PARAMETERS: {name}: {text}")


def shift():
    return next(iter(memory.TEXT_CELL_CALLS.values()))["shift"]


def shaped():
    """True where TEXT_CELL_CALLS gives the cells' shift this reads (a bit of a halfword's past the byte); else the rule
    is left to TEXT_CELL_CALLS' own check of its shape, which stops the decompile."""
    found = [entry.get("shift") for entry in memory.TEXT_CELL_CALLS.values()]
    return len(found) == 1 and isinstance(found[0], int) and 8 < found[0] < 16


def is_reg(node, register):
    return isinstance(node, ir.Reg) and node.index == register


def peel(node):
    """'node' without its widenings and narrowings to 16 bits or more (zext, trunc, fits)."""
    while isinstance(node, ir.Op) and node.name in ("zext", "trunc", "fits") and len(node.args) == 1 \
            and node.bits >= 16 and node.args[0].bits >= 16:
        node = node.args[0]
    return node


def mentions(function, register):
    """True where the function writes or reads the register (its IR's own statements)."""
    for block in function.blocks.values():
        for statement in block.statements + [block.end]:
            if isinstance(statement, ir.SetReg) and statement.index == register or any(
                    is_reg(node, register) for expression in ir.statement_expressions(statement)
                    for node in ir.walk(expression)):
                return True
    return False


def placed(statement, like):
    """'statement' at the place of the original's 'like' (its origin), for the symbols' lines of that address."""
    statement.origin = getattr(like, "origin", None)
    return statement


def widen(built, flow, found, names):
    """Adds each function's colour register to its signature's parameters (decompile.py, once the signatures are made:
    before the arguments each function takes are worked out)."""
    check_options()    # (before anything is taken)
    if not shaped():
        return
    by_name = {name: entry for entry, name in names.items()}
    for name, (cell, colour) in sorted(memory.CELL_PAIR_PARAMETERS.items()):
        entry = by_name.get(name)
        if entry is None or entry not in found or entry not in built:
            raise SystemExit(f"CELL_PAIR_PARAMETERS: {name} is no function of the program's")
        if not any(name in cells["functions"] for cells in memory.TEXT_CELL_CALLS.values()):
            raise SystemExit(f"CELL_PAIR_PARAMETERS: {name} is no function of TEXT_CELL_CALLS'")
        signature = found[entry]
        if ("r", cell) not in signature.params:
            refuse(name, f"R{cell} is no parameter of its")
        if ("r", cell) in signature.results:
            refuse(name, f"R{cell} handed back")
        if colour in signatures.CONTEXT or ("r", colour) in signature.params | signature.results \
                or mentions(built[entry], colour):
            refuse(name, f"R{colour} one of its own")
        signature.params = set(signature.params) | {("r", colour)}
        summary = flow.summaries[entry]    # (what it reads: its callers keep what they hand it there)
        summary.reads |= dataflow.register_parts(colour, 0xFF)
        summary.base |= dataflow.register_parts(colour, 0xFF)
        WIDENED[entry] = name


def callee_of(statement, names):
    target = getattr(statement, "target", None) if isinstance(statement, (ir.Call, ir.TailCall)) else None
    return names.get(target & 0xFFFFFF) if target is not None else None


def run(function, flow, signature, name, names):
    """The callers' constants and the function's own loop (decompile.py's per-function hook); True if it changed it."""
    if not shaped():
        return False
    changed = callers(function, flow, signature, name, names)
    if name in memory.CELL_PAIR_PARAMETERS:
        callee(function, flow, signature, name)
        changed = True
    return changed


def callers(function, flow, signature, name, names):
    """Each call of a function of the option: the constant cell only it reads, its character and its colour apart."""
    calls = [(block, statement) for block in function.blocks.values() for statement in block.statements + [block.end]
             if callee_of(statement, names) in memory.CELL_PAIR_PARAMETERS]
    if not calls:
        return False
    for _block, call in calls:
        callee_name = callee_of(call, names)
        colour = memory.CELL_PAIR_PARAMETERS[callee_name][1]
        if colour in signatures.CONTEXT or ("r", colour) in signature.params | signature.results \
                or mentions(function, colour):
            refuse(name, f"R{colour} one of its own, and {callee_name}'s colour")
    used, held = {}, {}
    for block, call in calls:
        callee_name = callee_of(call, names)
        cell, colour = memory.CELL_PAIR_PARAMETERS[callee_name]
        if cell not in used:
            used[cell] = register_halves.uses(function, flow, cell, signature.results)
        reached = used[cell].get(id(call))
        definitions = reached[1] if reached is not None else ()
        if len(definitions) != 1 or next(iter(definitions))[0] != register_halves.OWN:
            refuse(name, f"a call of {callee_name} whose R{cell} is no constant only it reads")
        made = next(iter(definitions))[1]
        write = next((statement for statement in block.statements if id(statement) == made), None)
        if not (isinstance(write, ir.SetReg) and isinstance(write.value, ir.Const)) \
                or any(made in {which for _kind, which in found[1]} for key, found in used[cell].items()
                       if key != id(call)):
            refuse(name, f"a call of {callee_name} whose R{cell} is no constant only it reads")
        value = write.value.value
        if value >> 16:
            refuse(name, f"a constant 0x{value:X} handed to {callee_name}'s cell wider than a cell")
        at = next(at for at, each in enumerate(block.statements) if each is write)
        write.value = ir.Const(value & ((1 << shift()) - 1), write.value.bits)    # (the same write: what the passes
        # before found of it stays its)
        kept = held.get((id(block), colour))
        if kept is not None and kept[1] == value >> shift():
            since = next(index for index, each in enumerate(block.statements) if each is kept[0])
            if any(isinstance(each, (ir.Call, ir.TailCall, ir.Effect)) and callee_of(each, names) not in WIDENED.values()
                   for each in block.statements[since:at]):
                kept = None    # (another call or an effect in between: the colour written again)
        if kept is None or kept[1] != value >> shift():    # (the caller's own value of it holds through the calls
            # of the block's functions of the option: their register is their own variable, the C's parameter)
            written = placed(ir.SetReg(colour, ir.Const(value >> shift(), 32)), write)
            block.statements[at + 1:at + 1] = [written]
            held[(id(block), colour)] = (written, value >> shift())
        CALLS.append((name, callee_name, value))
    return True


def callee(function, flow, signature, name):
    """The function's loop: its copy of the cell the character alone, the colour a register of its own."""
    cell, colour = memory.CELL_PAIR_PARAMETERS[name]
    statements = [(block, statement) for block in function.blocks.values()
                  for statement in block.statements + [block.end]]
    found = register_halves.uses(function, flow, cell, signature.results)
    copies = [statement for _block, statement in statements if id(statement) in found]
    if len(copies) != 1 or not isinstance(copies[0], ir.SetReg) or not is_reg(peel(copies[0].value), cell) \
            or found[id(copies[0])][1] != {(register_halves.FOREIGN, "entry")}:
        refuse(name, f"R{cell} read otherwise than copied once into a register of the loop's")
    copy = copies[0]
    loop = copy.index
    step = 1 << shift()
    steps, stores = [], []
    for block, statement in statements:
        if isinstance(statement, ir.SetReg) and statement.index == loop and statement is not copy:
            added = peel(statement.value)
            if not (isinstance(added, ir.Op) and added.name == "add" and len(added.args) == 2
                    and is_reg(peel(added.args[0]), loop) and isinstance(added.args[1], ir.Const)
                    and added.args[1].value and added.args[1].value % step == 0):
                refuse(name, f"R{loop}, the cell's copy, written otherwise than stepped by whole colours")
            steps.append((block, statement, added.args[1].value // step))
    own = register_halves.uses(function, flow, loop, signature.results)
    for block, statement in statements:
        if id(statement) not in own or any(statement is each for _b, each, _s in steps):
            continue
        if not (isinstance(statement, ir.Store) and statement.bits == 16 and is_reg(peel(statement.value), loop)):
            refuse(name, f"R{loop}, the cell's copy, read otherwise than stored into a cell")
        stores.append((block, statement))
    if not steps or not stores:
        refuse(name, f"R{loop}, the cell's copy, never stepped by a colour or stored")
    for statement in [each[1] for each in steps + stores]:
        reached = own.get(id(statement))
        if reached is None or any(kind != register_halves.OWN for kind, _which in reached[1]):
            refuse(name, f"R{loop}, the cell's copy, of a value from a call or an effect")
    mine = colour    # (the parameter itself, stepped: colour++)
    for block, statement, colours in steps:
        at = next(at for at, each in enumerate(block.statements) if each is statement)
        block.statements[at] = placed(ir.SetReg(mine, ir.op("add", (ir.Reg(mine, 32), ir.Const(colours, 32)), 32)),
                                      statement)
    for block, statement in stores:
        at = next(at for at, each in enumerate(block.statements) if each is statement)
        value = ir.op("or", (ir.Reg(loop, 32), ir.op("shl", (ir.Reg(mine, 32), ir.Const(shift(), 32)), 32)), 32)
        block.statements[at] = placed(ir.Store(statement.address, ir.op("trunc", (value,), 16), 16), statement)
    TAKEN.append((name, cell, colour, loop, mine, len(steps)))


def cell_or(splitter, node):
    """(character, colour, bound) of a store of the function's loop: its character or-ed with its colour shifted into
    place (the text cells' rule): the character's register and the colour's, a variable of its own; None for any other
    value."""
    from . import cell_params
    writer = splitter.writer
    row = next((row for row in TAKEN if row[0] == writer.function.name), None)
    if row is None or len(node.args) != 2:
        return None
    _name, _cell, _colour, loop, mine, _steps = row
    character, shifted = (peel(arg) for arg in node.args)
    if not (is_reg(character, loop) and isinstance(shifted, ir.Op) and shifted.name == "shl"
            and is_reg(peel(shifted.args[0]), mine) and isinstance(shifted.args[1], ir.Const)
            and shifted.args[1].value == splitter.shift):
        return None
    colour = peel(shifted.args[0])
    return character, cell_params.ParamColour(mine, writer.vars.use_name(colour)), splitter.mask


def check_used(names):
    """Stops where a function of the option was taken nowhere, or no caller handed it a constant (decompile.py, after
    the functions' cleanup)."""
    if not shaped():
        return
    done = {row[0] for row in TAKEN}
    for name in sorted(memory.CELL_PAIR_PARAMETERS):
        if name not in names:
            raise SystemExit(f"CELL_PAIR_PARAMETERS: {name} is no function of the program's")
        if name not in done:
            refuse(name, "its loop taken nowhere")
        if not any(callee_name == name for _caller, callee_name, _value in CALLS):
            refuse(name, "no call of it with a constant cell")


def check_options():
    """Stops where memory.CELL_PAIR_PARAMETERS is not of its shape."""
    if not isinstance(memory.CELL_PAIR_PARAMETERS, dict) or not all(
            isinstance(name, str) and isinstance(pair, tuple) and len(pair) == 2
            and all(isinstance(register, int) and 0 <= register < 29 for register in pair) and pair[0] != pair[1]
            for name, pair in memory.CELL_PAIR_PARAMETERS.items()):
        raise SystemExit("CELL_PAIR_PARAMETERS: function names and two registers (0-28) each, the cell's and its "
                         "colour's")
