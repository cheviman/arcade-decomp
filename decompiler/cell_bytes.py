"""
Name:        cell_bytes.py
Description: a register of the text layer's cells whose low byte a loop replaces with a character, the part above it
             kept, as the character's byte apart from what is kept (memory.CELL_CHARACTER_BYTES)
Version:     0.1.0
Created:     17-12-2026
Modified:    17-12-2026
Author:      Sebastian Toyos

(step 9, t9f) The text layer's functions make their characters a byte at a time in a register that holds more: the
loops of the text records ("mov.b [R19+], R9" over the character's ninth bit, character_high << 8), test_mode_draw_texts'
over the ninth bit its colour codes give, print_hex_digits' over the cell its callers hand it (the colour above the
character), and test_mode_draw_hex_number's 'A'-'F' step ("add.b #7, R1" on '0' + a digit in the digits' colour). The C
kept each as a partial write of the register: cell = (cell & ~0xFFu) | characters[0], the kept part put back into the
value at every character.

memory.CELL_CHARACTER_BYTES = {function: register}. In each, the register's partial writes of its low byte
(r = (r & 0xFFFFFF00) | zext(x), x of 8 bits) are taken in one of two ways, the first that applies to each:
  - folded: a write whose byte is the register's own byte plus a constant, where the register's low byte is at most a
    bound on every way to the write so that the add carries nothing out of the byte, is the add of the whole register,
    r = r + k (the 'A'-'F' step: the byte '0' + a digit, the digit a remainder of a division by 16, at most 0x3F);
  - split: the register keeps what is above the byte, which only its whole writes set (their value's low byte known 0)
    or the function is handed (a parameter of memory.CELL_PARAMETERS' kind "cell", whose callers hand the cell of
    character 0, or a register that is no parameter, 0 in the C), and a register the function does not use takes the
    byte: each partial write a write of the byte register (characters[0]), an or of a byte into the register's zero
    byte too, each whole write the register's and 0 into the byte's, each read of the low byte the byte register's,
    and each read of the whole value the two or-ed together (character_high | character: the character's ninth bit
    and its byte, or the cell's colour and its character), with no bit in common.
Then, in the function, a store of a register that is 0 on every way to it (zero_facts.py: the branches' conditions
followed) stores 0: print_hex_digits clears the cells before the number's digits with the number it has shifted down
to 0 (the loop ends when its higher digits are 0 while it still has cells to write).

Checked on the program's IR before anything is changed (each stops the decompile): a function that is none of the
program's, a register no function's statement writes a byte of; a whole write whose low byte may not be 0, an or of a
byte into the register where its byte may not be 0; a read of the register's other bits than the low byte inside the
byte's own value; the register read whole by a call, an effect or the way out (what they read is the original's whole
value); a value of the register from a call or an effect, or the function's start where it is a parameter of another
kind; no register free for the byte. After the C, a function of the option where nothing was taken.
"""
from v60 import ir

from . import cpu
from . import memory
from . import register_halves
from . import scratch_webs
from . import signatures
from . import zero_facts

KEEP = 0xFFFFFF00
# what was taken: (function, register, the byte's register or None, partial writes split, adds folded, stores of 0)
TAKEN = []
# the functions of CELL_PARAMETERS that only hand a "cell" parameter on and that the program calls nowhere (unused)
UNCALLED = set()
# the functions of CELL_PARAMETERS that only hand a "cell" parameter on, checked: (function, register)
HANDED_ON = set()


def refuse(name, text):
    raise SystemExit(f"CELL_CHARACTER_BYTES: {name}: {text}")


def is_reg(node, register):
    return isinstance(node, ir.Reg) and node.index == register


def byte_write(value, register):
    """X of a write of the low byte alone, (r & 0xFFFFFF00) | zext(X) with X of 8 bits, or None."""
    if not (isinstance(value, ir.Op) and value.name == "or" and value.bits == 32 and len(value.args) == 2):
        return None
    for kept, written in (value.args, value.args[::-1]):
        if isinstance(kept, ir.Op) and kept.name == "and" and is_reg(kept.args[0], register) \
                and isinstance(kept.args[1], ir.Const) and kept.args[1].value == KEEP \
                and isinstance(written, ir.Op) and written.name == "zext" and written.args[0].bits == 8:
            return written.args[0]
    return None


def byte_or(value, register):
    """X of an or of a byte into the register, r | zext(X) with X of 8 bits, or None."""
    if not (isinstance(value, ir.Op) and value.name == "or" and value.bits == 32 and len(value.args) == 2):
        return None
    for kept, written in (value.args, value.args[::-1]):
        if is_reg(kept, register) and isinstance(written, ir.Op) and written.name == "zext" \
                and written.args[0].bits == 8:
            return written.args[0]
    return None


def low_read(node, register):
    """True for a read of the register's low byte: (uint8_t)r."""
    return isinstance(node, ir.Op) and node.name in ("trunc", "fits") and node.bits <= 8 and is_reg(node.args[0], register)


def reads_register(node, register):
    return any(is_reg(each, register) for each in ir.walk(node))


class Function:
    """The function's statements by id and the definitions of its registers reaching each read
    (register_halves.uses, worked out on demand)."""

    def __init__(self, function, flow, signature):
        self.function = function
        self.flow = flow
        self.results = signature.results
        self.statements = {}
        for block in function.blocks.values():
            for statement in block.statements + [block.end]:
                self.statements[id(statement)] = statement
        self.temps = {}
        for statement in self.statements.values():
            if isinstance(statement, ir.SetTemp):
                self.temps.setdefault(statement.temp.name, []).append(statement)
        self.found = {}

    def definitions(self, register, statement):
        """The definitions of the register reaching 'statement' (OWN or FOREIGN, register_halves'), or None where the
        statement does not read it."""
        if register not in self.found:
            self.found[register] = register_halves.uses(self.function, self.flow, register, self.results)
        reached = self.found[register].get(id(statement))
        return None if reached is None else reached[1]

    def byte_max(self, node, at, seen=frozenset()):
        """The most the low byte of 'node' can be, read at the statement 'at', where no add wraps it; None if unknown."""
        if isinstance(node, ir.Const):
            return node.value & 0xFF
        if isinstance(node, ir.Op):
            name, args = node.name, node.args
            if name in ("zext", "fits", "trunc") and node.bits >= 8 and args[0].bits >= 8:
                return self.byte_max(args[0], at, seen)
            if name == "shl" and isinstance(args[1], ir.Const) and args[1].value >= 8:
                return 0
            if name == "and" and len(args) == 2:
                masks = [arg.value & 0xFF for arg in args if isinstance(arg, ir.Const)]
                others = [self.byte_max(arg, at, seen) for arg in args if not isinstance(arg, ir.Const)]
                known = [value for value in masks + others if value is not None]
                return min(known) if known else None
            if name == "or" and len(args) == 2:
                parts = [self.byte_max(arg, at, seen) for arg in args]
                if None in parts:
                    return None
                return (1 << max(parts).bit_length()) - 1
            if name == "add" and len(args) == 2:
                parts = [self.byte_max(arg, at, seen) for arg in args]
                if None in parts or sum(parts) > 0xFF:
                    return None
                return sum(parts)
            return None
        if isinstance(node, ir.Temp):
            settings = self.temps.get(node.name, [])
            if len(settings) != 1 or ("t", node.name) in seen:
                return None
            return self.byte_max(settings[0].value, settings[0], seen | {("t", node.name)})
        if isinstance(node, ir.Reg):
            definitions = self.definitions(node.index, at)
            if not definitions:
                return None
            bounds = []
            for kind, which in definitions:
                if (node.index, which) in seen:
                    return None    # (a loop: no bound)
                statement = self.statements.get(which) if kind == register_halves.OWN else None
                if isinstance(statement, ir.SetReg):
                    bounds.append(self.byte_max(statement.value, statement, seen | {(node.index, which)}))
                    continue
                effect = self.statements.get(which) if kind == register_halves.FOREIGN else None
                bounds.append(remainder_bound(effect, node.index))
            return None if None in bounds else max(bounds)
        return None


def remainder_bound(effect, register):
    """The most the remainder of a division by a constant can be where the effect leaves it in 'register' ("divu"/
    "divux" by a constant of at most 0x100 into the pair whose second register is this one); None otherwise."""
    if not (isinstance(effect, ir.Effect) and effect.name in ("divu", "divux") and len(effect.args) == 3):
        return None
    divisor, pair, _address = effect.args
    if not (isinstance(divisor, ir.Const) and isinstance(pair, ir.Const) and 0 < divisor.value <= 0x100
            and pair.value + 1 == register):
        return None
    return divisor.value - 1


def fold(found, register, name, apply=True):
    """The partial writes of the register whose byte is its own byte plus a constant that carries nothing out of it,
    as adds of the whole register (with 'apply' False, only counted); how many."""
    folded = 0
    for statement in list(found.statements.values()):
        if not (isinstance(statement, ir.SetReg) and statement.index == register):
            continue
        written = byte_write(statement.value, register)
        if not (isinstance(written, ir.Op) and written.name == "add" and len(written.args) == 2):
            continue
        own, constant = written.args
        if not (low_read(own, register) and isinstance(constant, ir.Const)):
            continue
        bound = found.byte_max(ir.Reg(register, 32), statement)
        if bound is None or bound + (constant.value & 0xFF) > 0xFF:
            continue
        if apply:
            statement.value = ir.op("add", (ir.Reg(register, 32), ir.Const(constant.value & 0xFF, 32)), 32)
        folded += 1
    return folded


def low_reads(node, register, byte):
    """'node' with its reads of the register's low byte read from the byte's register; None where it reads the
    register otherwise."""
    if is_reg(node, register):
        return None
    if low_read(node, register):
        return ir.Op(node.name, (ir.Reg(byte, 32),), node.bits)
    if isinstance(node, ir.Op):
        args = []
        for arg in node.args:
            new = low_reads(arg, register, byte)
            if new is None:
                return None
            args.append(new)
        return node if all(new is old for new, old in zip(args, node.args)) else ir.Op(node.name, tuple(args), node.bits)
    if isinstance(node, ir.Load):
        address = low_reads(node.address, register, byte)
        if address is None:
            return None
        return node if address is node.address else ir.Load(address, node.bits)
    return node


def whole_reads(node, register, byte):
    """'node' with its reads of the register's low byte read from the byte's register and its reads of the whole value
    as the two or-ed together."""
    if is_reg(node, register):
        return ir.Op("or", (node, ir.Reg(byte, 32)), 32)
    if low_read(node, register):
        return ir.Op(node.name, (ir.Reg(byte, 32),), node.bits)
    if isinstance(node, ir.Op):
        args = tuple(whole_reads(arg, register, byte) for arg in node.args)
        return node if all(new is old for new, old in zip(args, node.args)) else ir.Op(node.name, args, node.bits)
    if isinstance(node, ir.Load):
        address = whole_reads(node.address, register, byte)
        return node if address is node.address else ir.Load(address, node.bits)
    return node


def split(found, register, name, signature):
    """The register's partial writes of its low byte split off into a register of their own (the module's notes);
    how many."""
    function, flow = found.function, found.flow
    writes = [statement for statement in found.statements.values()
              if isinstance(statement, ir.SetReg) and statement.index == register]
    partial = {id(statement) for statement in writes if byte_write(statement.value, register) is not None}
    if not partial:
        return 0, None
    ored = {id(statement) for statement in writes
            if id(statement) not in partial and byte_or(statement.value, register) is not None}
    whole = [statement for statement in writes if id(statement) not in partial | ored]
    for statement in whole:
        if found.byte_max(statement.value, statement) != 0:
            refuse(name, f"a whole write of R{register} whose low byte may not be 0")
    parameter = ("r", register) in signature.params
    kind = memory.CELL_PARAMETERS.get(name, {}).get(register)
    for statement_id, statement in found.statements.items():
        definitions = found.definitions(register, statement)
        if definitions is None:
            continue
        if register_halves.implicit_read(flow, statement, register, found.results):
            refuse(name, f"R{register} read whole by a call, an effect or the way out")
        for kind_of, which in definitions:
            if kind_of == register_halves.OWN:
                continue
            if which != "entry":
                refuse(name, f"a value of R{register} from a call or an effect")
            if parameter and kind != "cell":
                refuse(name, f"R{register} handed in, and no parameter of CELL_PARAMETERS' kind \"cell\"")
        if statement_id in ored and not all(
                kind_of == register_halves.OWN and which in {id(each) for each in whole}
                for kind_of, which in definitions):
            refuse(name, f"an or of a byte into R{register} where its byte may not be 0")
    taken = scratch_webs.used_registers(function, flow) | scratch_webs.registers_of(
        signature.params | signature.results) | set(signatures.CONTEXT)
    free = [index for index in range(29) if cpu.kept(index) and index not in taken]
    if not free:
        refuse(name, f"no register free for R{register}'s byte")
    byte = free[-1]    # (the last: the passes after this one take the first free registers for theirs)
    plan = {}
    for statement_id, statement in found.statements.items():
        if statement_id in partial | ored:
            written = byte_write(statement.value, register) if statement_id in partial \
                else byte_or(statement.value, register)
            value = low_reads(written, register, byte)
            if value is None:
                refuse(name, f"a byte of R{register} made of its other bits")
            plan[statement_id] = [ir.SetReg(byte, ir.zext(value, 32))]
        elif isinstance(statement, ir.SetReg) and statement.index == register:
            value = low_reads(statement.value, register, byte)
            if value is None:
                refuse(name, f"a whole write of R{register} made of its kept part")
            plan[statement_id] = [ir.SetReg(register, value), ir.SetReg(byte, ir.Const(0, 32))]
        elif found.definitions(register, statement) is not None:
            plan[statement_id] = None    # (its reads, changed in place below)
    for block in function.blocks.values():
        statements = []
        for statement in block.statements:
            replaced = plan.get(id(statement), False)
            if replaced is False:
                statements.append(statement)
                continue
            if replaced is None:
                changed = [whole_reads(expression, register, byte) for expression in ir.statement_expressions(statement)]
                table = {id(old): new for old, new in zip(ir.statement_expressions(statement), changed)}
                ir.map_statement(statement, lambda node, table=table: table.get(id(node)))
                statements.append(statement)
                continue
            for each in replaced:
                each.origin = getattr(statement, "origin", None)
            statements += replaced
        block.statements = statements
        if id(block.end) in plan:
            changed = [whole_reads(expression, register, byte) for expression in ir.statement_expressions(block.end)]
            table = {id(old): new for old, new in zip(ir.statement_expressions(block.end), changed)}
            ir.map_statement(block.end, lambda node, table=table: table.get(id(node)))
    return len(partial), byte


def narrow(found, byte):
    """The byte register's writes of its own byte plus a constant that carries nothing out of it, as the add of the
    register itself (it holds the byte alone: every write of it is a byte, 0, or such an add); how many."""
    count = 0
    for statement in list(found.statements.values()):
        if not (isinstance(statement, ir.SetReg) and statement.index == byte and isinstance(statement.value, ir.Op)
                and statement.value.name == "zext" and statement.value.args[0].bits == 8):
            continue
        inner = statement.value.args[0]
        if not (isinstance(inner, ir.Op) and inner.name == "add" and len(inner.args) == 2
                and low_read(inner.args[0], byte) and isinstance(inner.args[1], ir.Const)):
            continue
        constant = inner.args[1].value & 0xFF
        bound = found.byte_max(ir.Reg(byte, 32), statement)
        if bound is None or bound + constant > 0xFF:
            continue
        statement.value = ir.op(inner.name, (ir.Reg(byte, 32), ir.Const(constant, 32)), 32)
        count += 1
    return count


def zero_stores(function, name):
    """The stores of a register (or a part of one) that is 0 on every way to them, as stores of 0; how many."""
    count = 0
    for block in function.blocks.values():
        for statement in block.statements:
            if not isinstance(statement, ir.Store) or isinstance(statement.value, ir.Const):
                continue
            value = statement.value
            while isinstance(value, ir.Op) and value.name in ("trunc", "fits", "zext") and len(value.args) == 1:
                value = value.args[0]
            if isinstance(value, (ir.Reg, ir.Temp)) and zero_facts.is_zero(function, statement, statement.value):
                statement.value = ir.Const(0, statement.bits)
                count += 1
    return count


def text_functions():
    found = set()
    for entry in memory.TEXT_CELL_CALLS.values():
        found |= set(entry["functions"])
    return found


def hand_on(function, flow, signature, name, names):
    """A function of CELL_PARAMETERS whose "cell" parameter it only hands on (no function of TEXT_CELL_CALLS'): every
    read of the parameter is what a call (or a tail call) of a function that takes a "cell" in the same register reads."""
    from . import cell_params
    for register, kind in sorted(memory.CELL_PARAMETERS.get(name, {}).items()):
        if kind != "cell":
            continue
        for statement, definitions in register_halves.uses(function, flow, register, signature.results).values():
            if not any(definition == (register_halves.FOREIGN, "entry") for definition in definitions):
                continue    # (a value of its own, not the parameter)
            target = getattr(statement, "target", None) if isinstance(statement, (ir.Call, ir.TailCall)) else None
            callee = names.get(target & 0xFFFFFF) if target is not None else None
            if callee is None or cell_params.kind_of(callee, register) != "cell" \
                    or any(is_reg(node, register) for expression in ir.statement_expressions(statement)
                           for node in ir.walk(expression)):
                raise SystemExit(f"CELL_PARAMETERS: {name}: its \"cell\" R{register} read otherwise than handed on to a "
                                 f"function that takes a \"cell\" there")
        HANDED_ON.add((name, register))
        cell_params.taken.add((name, register))


def run(function, flow, signature, name, names=None):
    """memory.CELL_CHARACTER_BYTES in the function ('name'); True if it changed it."""
    check_options()    # (before any function's: a register past R28 is no register)
    if names is not None and name in memory.CELL_PARAMETERS and name not in text_functions():
        hand_on(function, flow, signature, name, names)
    register = memory.CELL_CHARACTER_BYTES.get(name)
    if register is None:
        return False
    found = Function(function, flow, signature)
    if not any(isinstance(statement, ir.SetReg) and statement.index == register
               and (byte_write(statement.value, register) is not None
                    or byte_or(statement.value, register) is not None)
               for statement in found.statements.values()):
        refuse(name, f"no write of R{register}'s low byte alone")
    partial = sum(1 for statement in found.statements.values() if isinstance(statement, ir.SetReg)
                  and statement.index == register and byte_write(statement.value, register) is not None)
    folded, count, byte = 0, 0, None
    if fold(found, register, name, apply=False) == partial:
        folded = fold(found, register, name)    # (every byte write an add that carries nothing out)
    else:
        count, byte = split(found, register, name, signature)
        folded = narrow(Function(function, flow, signature), byte) if byte is not None else 0
    if byte is not None:
        function.__dict__.pop("_zero_facts", None)
    zeros = zero_stores(function, name)
    TAKEN.append((name, register, byte, count, folded, zeros))
    return True


def owner(name, register):
    """The register whose character byte 'register' holds in the function 'name' (split off it), else 'register'."""
    return next((row[1] for row in TAKEN if row[0] == name and row[2] == register), register)


def check_used(names, built=None, entries=None):
    """Stops where a function of memory.CELL_CHARACTER_BYTES is none of the program's ('names': the functions'), or
    nothing of it was taken (decompile.py, after the functions' cleanup); notes the functions that only hand a "cell"
    on that no function of 'built' calls ('entries': entry -> name)."""
    if built is not None:
        callees = set()
        for function in built.values():
            for block in function.blocks.values():
                for statement in block.statements + [block.end]:
                    target = getattr(statement, "target", None) if isinstance(statement, (ir.Call, ir.TailCall)) \
                        else None
                    if target is not None:
                        callees.add(entries.get(target & 0xFFFFFF))
        UNCALLED.update(name for name, _register in HANDED_ON if name not in callees)
    done = {row[0] for row in TAKEN}
    for name, register in sorted(memory.CELL_CHARACTER_BYTES.items()):
        if name not in names:
            raise SystemExit(f"CELL_CHARACTER_BYTES: {name} is no function of the program's")
        if name not in done:
            raise SystemExit(f"CELL_CHARACTER_BYTES: {name}: R{register} taken nowhere")


def check_options():
    """Stops where memory.CELL_CHARACTER_BYTES is not of its shape."""
    if not isinstance(memory.CELL_CHARACTER_BYTES, dict) or not all(
            isinstance(name, str) and isinstance(register, int) and 0 <= register < 29
            for name, register in memory.CELL_CHARACTER_BYTES.items()):
        raise SystemExit("CELL_CHARACTER_BYTES: function names and a register (0-28) each")


# ---- the "cell" parameter (memory.CELL_PARAMETERS' kind, step 9 t9f) ----

def halve_cell(writer, value, callee):
    """The colour of a constant cell a caller hands as a "cell" (the cells' word of character 0): its colour, the bits
    above the character's (cell_params.halve's kind "cell")."""
    from . import cell_params
    shift = next(iter(memory.TEXT_CELL_CALLS.values()))["shift"]
    if value >> 16:
        cell_params.refuse(writer, f"a constant 0x{value:X} handed to {callee}'s cell wider than a cell")
    if value & ((1 << shift) - 1):
        cell_params.refuse(writer, f"a constant 0x{value:X} handed to {callee}'s cell with a character")
    return value >> shift


def cell_or(splitter, node):
    """(character, colour, bound) of a "cell" parameter or-ed with a character (cell | character, cell_bytes' split):
    the parameter's colour and the other's character, which must have no colour and fit the character's bits; None
    where neither side is such a parameter."""
    from . import cell_params
    from . import draw_calls
    writer = splitter.writer
    if len(node.args) != 2:
        return None
    for index, arg in enumerate(node.args):
        register = cell_params.unwrap(arg)
        if not (isinstance(register, ir.Reg)
                and cell_params.kind_of(writer.function.name, register.index) == "cell"):
            continue
        if set(draw_calls.definitions(writer, register)) != {("entry", register.index)}:
            cell_params.refuse(writer, f"a cell parameter's register (R{register.index}) read where another value may "
                                       "reach it")
        if any(("entry", register.index) in definitions for definitions in writer.vars.implicit.values()):
            cell_params.refuse(writer, f"a cell parameter (R{register.index}) handed on as it is (a call's or the end's)")
        character, colour, bound = splitter.split(node.args[1 - index])
        if colour != 0 or bound is None or bound > splitter.mask:
            cell_params.refuse(writer, f"a cell parameter (R{register.index}) or-ed with a value that may hold a colour")
        cell_params.taken.add((writer.function.name, register.index))
        return character, cell_params.ParamColour(register.index, writer.vars.use_name(register)), bound
    return None
