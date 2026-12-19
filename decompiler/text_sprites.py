"""
Name:        text_sprites.py
Description: the text's sprites as the video layer's call, before the data flow (memory.TEXT_SPRITE_CALLS)
Version:     0.1.0
Created:     14-12-2026
Modified:    14-12-2026
Author:      Sebastian Toyos

A function that writes a sprite per character of a text (OutRunners' draw_text_sprites) writes each entry whole in one
block, every word of it from a register its callers set: the font's two command words and its size (the program's
tables, the screen's bit or-ed into the size's high half), the place, the image (the font's place in the sprite ROM
plus 8 times the character) and the palette. The text's sprites have no image record: the font's words are the
program's data in the chip's format. So the call is the text sprite's own, call(entry, y, x, character, palette,
screen's bit), and the back-end of the port holds the font's words and packs the chip's 8 words.

This runs before the data flow is worked out (as held_numbers.py), so that the registers that only carried the font's
words go out of the function's signature by themselves, and their callers' setting of them with them: the stores of the
entries become one effect each (ir.Effect, its name the call), the entry's pointer moved on by the record's size after
it, and the character taken before the function makes the image's place of it.

What is proved, else the decompile stops:
- in the function, one block writes the entries: through each of the entry registers, the five stores of a record (the
  words register at 0, the size register at 4, the place register at 8, the character's image at 12 and the palette at
  14, the pointer moved on between them by constants that add up to the record's size), no other store, call or effect,
  and nothing else reads the entry registers; the image is (the character << 3) + the font register's low half, the
  character's low half as the block starts;
- the blocks that reach that block (it too) write neither the words, the size nor the font register, nor a register
  the screen's bit is read through, and store, call and do nothing else;
- every way into the function is a call or a tail call to it, in a block that, before it, stores, calls and does
  nothing else, and sets the words register to the words table's 32 bits, the size register to the size table's 32
  bits or-ed with a 16-bit value shifted 16 up (the screen's bit: one place, the same at every call, read through
  registers the block does not write), and the font register's low half to the font table's 16 bits; no function
  takes the function's address as a value.
So the call's back-end, which writes the words table, the size table with the screen's bit or-ed into its high half,
the font table plus 8 times the character, the place and the palette, writes the same 8 words.
"""
from v60 import ir

from . import memory

# the calls made, by name (emit.py prints their effects)
CALLS = set()

RECORD = {0: ("words", 32), 4: ("size", 32), 8: ("place", 32), 12: ("image", 16), 14: ("palette", 16)}
RECORD_SIZE = 16
LOW_HALF_KEPT = 0xFFFF0000
KEYS = {"call", "words", "size", "font", "place", "palette", "character", "entries"}


def check_options(calls):
    """Stops where memory.TEXT_SPRITE_CALLS is not of its shape."""
    for name, entry in sorted(calls.items()):
        if set(entry) != KEYS:
            raise SystemExit(f"TEXT_SPRITE_CALLS: {name}: an entry names its call, words, size and font (each a "
                             "register and a table), place, palette, character and entries (registers)")
        if not isinstance(entry["call"], str) or not entry["call"].isidentifier():
            raise SystemExit(f"TEXT_SPRITE_CALLS: {name}: the call {entry['call']!r} is no name of the C")
        registers = [entry[key][0] for key in ("words", "size", "font")] \
            + [entry[key] for key in ("place", "palette", "character")] + list(entry["entries"])
        if len(set(registers)) != len(registers) or not all(isinstance(index, int) and 0 <= index < 29
                                                            for index in registers):
            raise SystemExit(f"TEXT_SPRITE_CALLS: {name}: its registers are not distinct registers of the CPU's")
        if len(entry["entries"]) < 1:
            raise SystemExit(f"TEXT_SPRITE_CALLS: {name}: no entry register")


def rewrite(functions, calls):
    """Rewrites the functions 'calls' names ('functions': entry -> Function; 'calls': memory.TEXT_SPRITE_CALLS)."""
    check_options(calls)
    by_name = {function.name: entry for entry, function in functions.items()}
    for name, entry in sorted(calls.items()):
        if name not in by_name:
            raise SystemExit(f"TEXT_SPRITE_CALLS: {name}: no such function")
        function = functions[by_name[name]]
        block, plan = _entries_block(function, entry)
        screen_bit = _callers(functions, by_name[name], entry)
        _reach(function, block, entry, screen_bit)
        _replace(function, block, plan, entry, screen_bit)
        CALLS.add(entry["call"])


def _statements(block):
    return block.statements + ([block.end] if block.end is not None else [])


def _value(node, env, temps):
    """'node' with the block's temporaries and the registers it wrote put in (a register it did not write stays
    itself: its value as the block starts), constants added up, x + 0 x, and the low half of a value whose low half
    was set alone that half."""
    if isinstance(node, ir.Temp):
        if node.name not in temps:
            raise SystemExit(f"TEXT_SPRITE_CALLS: a temporary {node.name} read before it is set")
        return temps[node.name]
    if isinstance(node, ir.Reg):
        return env.get(node.index, ir.Reg(node.index, 32))
    if isinstance(node, ir.Load):
        return ir.Load(_value(node.address, env, temps), node.bits)
    if not isinstance(node, ir.Op):
        return node
    args = tuple(_value(arg, env, temps) for arg in node.args)
    if node.name == "add" and len(args) == 2 and all(isinstance(arg, ir.Const) for arg in args):
        return ir.Const((args[0].value + args[1].value) & ir.MASKS[node.bits], node.bits)
    if node.name == "add" and len(args) == 2 and isinstance(args[1], ir.Const) and not args[1].value \
            and getattr(args[0], "bits", None) == node.bits:
        return args[0]
    if node.name == "trunc" and node.bits == 16:
        low = _low_half_set(args[0])
        if low is not None:
            return low
    return ir.Op(node.name, args, node.bits)


def _low_half_set(value):
    """The 16-bit value a write of a register's low half alone put there (or(and(r, FFFF0000), zext(low))), or None."""
    if not (isinstance(value, ir.Op) and value.name == "or" and len(value.args) == 2 and value.bits == 32):
        return None
    kept, low = value.args
    if isinstance(kept, ir.Op) and kept.name == "and" and isinstance(kept.args[1], ir.Const) \
            and kept.args[1].value == LOW_HALF_KEPT and isinstance(low, ir.Op) and low.name == "zext" \
            and low.args[0].bits == 16:
        return low.args[0]
    return None


def _trunc(value, bits=16):
    return ir.Op("trunc", (value,), bits)


def _entries_block(function, entry):
    """The block that writes the entries, and its plan: {entry register: (index of its first store, the indexes of
    its stores and moves)}."""
    entries = tuple(entry["entries"])
    candidates = {label for label, block in function.blocks.items()
                  if any(isinstance(statement, ir.Store) and statement.address in [ir.Reg(index, 32) for index in entries]
                         for statement in block.statements)}
    # (the first of the blocks that store through them: none of the others reaches it; the others come after, as
    # _reach checks, and are no business of this rule: the jump of the group's last entry, memory.RECORD_LINKS)
    found = [label for label in candidates if not (_reaching(function, label) - {label}) & candidates]
    if len(found) != 1:
        raise SystemExit(f"TEXT_SPRITE_CALLS: {function.name}: {len(found)} first blocks store through its entry "
                         "registers, not one")
    block = function.blocks[found[0]]
    env, temps = {}, {}
    offsets = {index: 0 for index in entries}
    stores = {index: {} for index in entries}
    taken = {index: [] for index in entries}
    first = {}
    character = ir.Reg(entry["character"], 32)
    image = ir.Op("add", (ir.Op("helper:shl", (_trunc(character), ir.Const(3, 8)), 16),
                          _trunc(ir.Reg(entry["font"][0], 32))), 16)
    expected = {"words": ir.Reg(entry["words"][0], 32), "size": ir.Reg(entry["size"][0], 32),
                "place": ir.Reg(entry["place"], 32), "image": image,
                "palette": _trunc(ir.Reg(entry["palette"], 32))}
    for index, statement in enumerate(block.statements):
        if isinstance(statement, (ir.Call, ir.Effect)):
            raise SystemExit(f"TEXT_SPRITE_CALLS: {function.name}: a call or an effect in the block that writes its "
                             "entries")
        if isinstance(statement, ir.SetReg) and statement.index in entries:
            value = statement.value
            if not (isinstance(value, ir.Op) and value.name == "add" and value.args[0] == ir.Reg(statement.index, 32)
                    and isinstance(value.args[1], ir.Const)):
                raise SystemExit(f"TEXT_SPRITE_CALLS: {function.name}: R{statement.index}, an entry register, is set "
                                 "to what is no move by a constant in the block that writes the entries")
            offsets[statement.index] += value.args[1].value
            taken[statement.index].append(index)
            continue
        if isinstance(statement, ir.Store):
            register = next((register for register in entries if statement.address == ir.Reg(register, 32)), None)
            if register is None:
                raise SystemExit(f"TEXT_SPRITE_CALLS: {function.name}: a store through no entry register in the block "
                                 "that writes the entries")
            offset = offsets[register]
            if offset not in RECORD or offset in stores[register] or RECORD[offset][1] != statement.bits:
                raise SystemExit(f"TEXT_SPRITE_CALLS: {function.name}: a store of {statement.bits} bits at "
                                 f"{offset} of R{register}'s record, no field of a text sprite's or one stored twice")
            what = RECORD[offset][0]
            value = _value(statement.value, env, temps)
            if value != expected[what]:
                raise SystemExit(f"TEXT_SPRITE_CALLS: {function.name}: the {what} stored at {offset} of "
                                 f"R{register}'s record is {value}, not {expected[what]}")
            stores[register][offset] = index
            taken[register].append(index)
            if offset == 0:
                first[register] = index
                for key in ("place", "palette"):
                    if entry[key] in env:
                        raise SystemExit(f"TEXT_SPRITE_CALLS: {function.name}: R{entry[key]}, the {key}, is written "
                                         f"before R{register}'s record is")
            continue
        for expression in ir.statement_expressions(statement):
            for node in ir.walk(expression):
                if isinstance(node, ir.Reg) and node.index in entries:
                    raise SystemExit(f"TEXT_SPRITE_CALLS: {function.name}: R{node.index}, an entry register, is read "
                                     "by what is no store of its record")
        if isinstance(statement, ir.SetTemp):
            temps[statement.temp.name] = _value(statement.value, env, temps)
        elif isinstance(statement, ir.SetReg):
            if statement.index in (entry["words"][0], entry["size"][0], entry["font"][0]):
                raise SystemExit(f"TEXT_SPRITE_CALLS: {function.name}: R{statement.index}, which carries the font's "
                                 "words, is written in the block that writes the entries")
            env[statement.index] = _value(statement.value, env, temps)
    for register in entries:
        if set(stores[register]) != set(RECORD) or offsets[register] != RECORD_SIZE:
            raise SystemExit(f"TEXT_SPRITE_CALLS: {function.name}: R{register}'s record is not stored whole (fields at "
                             f"{sorted(stores[register])}, moved on by {offsets[register]})")
        if any(index < first[register] for index in taken[register]):
            raise SystemExit(f"TEXT_SPRITE_CALLS: {function.name}: R{register} moves on before its record's first "
                             "field is stored")
    end = block.end
    if end is not None and any(isinstance(node, ir.Reg) and node.index in entries
                               for expression in ir.statement_expressions(end) for node in ir.walk(expression)):
        raise SystemExit(f"TEXT_SPRITE_CALLS: {function.name}: the block's end reads an entry register")
    return block, {register: (first[register], set(taken[register])) for register in entries}


def _references(functions, target):
    """(function, block, index into its statements and end, whether a call) of every statement of any function that
    names 'target': a call or a tail call to it, or anything else (a jump into it from another function, a call
    that may go there, its address as a 32-bit value)."""
    found = []
    for entry, function in sorted(functions.items()):
        for label, block in function.blocks.items():
            for index, statement in enumerate(_statements(block)):
                called = isinstance(statement, (ir.Call, ir.TailCall)) and statement.target == target
                named = target in getattr(statement, "choices", ()) or entry != target and isinstance(
                    statement, (ir.Goto, ir.Branch)) and target in (statement.target,
                                                                     getattr(statement, "otherwise", None))
                named = named or any(isinstance(node, ir.Const) and node.value == target and node.bits == 32
                                     for expression in ir.statement_expressions(statement)
                                     for node in ir.walk(expression))
                if called or named:
                    found.append((function, block, index, called and not named))
    return found


def _callers(functions, target, entry):
    """The place the screen's bit is read at, as its callers read it (an expression of the registers as their blocks
    start, which the blocks do not write)."""
    name = functions[target].name
    places = set()
    references = _references(functions, target)
    if not references:
        raise SystemExit(f"TEXT_SPRITE_CALLS: {name}: nothing calls it")
    for function, block, index, called in references:
        if not called:
            raise SystemExit(f"TEXT_SPRITE_CALLS: {function.name} takes {name} by what is no call of it")
        env, temps = {}, {}
        for other in block.statements[:index]:
            if isinstance(other, (ir.Store, ir.Call, ir.Effect)):
                raise SystemExit(f"TEXT_SPRITE_CALLS: {function.name} stores or calls before it calls {name}")
            if isinstance(other, ir.SetTemp):
                temps[other.temp.name] = _value(other.value, env, temps)
            elif isinstance(other, ir.SetReg):
                env[other.index] = _value(other.value, env, temps)
        words = env.get(entry["words"][0])
        if words != ir.Load(ir.Const(entry["words"][1], 32), 32):
            raise SystemExit(f"TEXT_SPRITE_CALLS: {function.name} calls {name} with R{entry['words'][0]} not the "
                             f"words table's 32 bits ({entry['words'][1]:06X})")
        size = env.get(entry["size"][0])
        table = ir.Load(ir.Const(entry["size"][1], 32), 32)
        bit = None
        if isinstance(size, ir.Op) and size.name == "or" and len(size.args) == 2 and table in size.args:
            other = size.args[1] if size.args[0] == table else size.args[0]
            if isinstance(other, ir.Op) and other.name == "helper:shl" and other.args[1] == ir.Const(16, 8) \
                    and isinstance(other.args[0], ir.Op) and other.args[0].name == "zext" \
                    and isinstance(other.args[0].args[0], ir.Load) and other.args[0].args[0].bits == 16:
                bit = other.args[0].args[0].address
        if bit is None:
            raise SystemExit(f"TEXT_SPRITE_CALLS: {function.name} calls {name} with R{entry['size'][0]} not the size "
                             f"table's 32 bits ({entry['size'][1]:06X}) with a halfword shifted 16 up or-ed in")
        if any(isinstance(node, (ir.Temp, ir.Load, ir.Flag)) or isinstance(node, ir.Reg) and node.index in env
               for node in ir.walk(bit)):
            raise SystemExit(f"TEXT_SPRITE_CALLS: {function.name}: the screen's bit's place is read through what "
                             "the block writes or loads")
        font = env.get(entry["font"][0])
        if font is None or _low_half_set(font) != ir.Load(ir.Const(entry["font"][1], 32), 16):
            raise SystemExit(f"TEXT_SPRITE_CALLS: {function.name} calls {name} with R{entry['font'][0]} whose low "
                             f"half is not the font table's 16 bits ({entry['font'][1]:06X})")
        places.add(bit)
    if len(places) != 1:
        raise SystemExit(f"TEXT_SPRITE_CALLS: {name}'s callers read the screen's bit at {len(places)} places")
    return places.pop()


def _reaching(function, label):
    """The labels of the blocks of 'function' from which the block 'label' is reached (it among them)."""
    predecessors = {}
    for other_label, other in function.blocks.items():
        for successor in other.successors():
            predecessors.setdefault(successor, set()).add(other_label)
    reaching, stack = set(), [label]
    while stack:
        current = stack.pop()
        if current in reaching:
            continue
        reaching.add(current)
        stack.extend(predecessors.get(current, ()))
    return reaching


def _reach(function, block, entry, screen_bit):
    """Stops where a block that reaches the entries' block writes what must hold as the function starts."""
    reaching = _reaching(function, block.label)
    if next(iter(function.blocks)) not in reaching:
        raise SystemExit(f"TEXT_SPRITE_CALLS: {function.name}: its start does not reach the block of its entries")
    kept = {entry["words"][0], entry["size"][0], entry["font"][0]}
    kept |= {node.index for node in ir.walk(screen_bit) if isinstance(node, ir.Reg)}
    for label in sorted(reaching, key=str):
        other = function.blocks[label]
        for statement in _statements(other):
            if isinstance(statement, ir.SetReg) and statement.index in kept:
                raise SystemExit(f"TEXT_SPRITE_CALLS: {function.name}: R{statement.index} is written before or in the "
                                 "block of its entries")
            if isinstance(statement, (ir.Call, ir.Effect, ir.TailCall)) \
                    or isinstance(statement, ir.Store) and other is not block:
                raise SystemExit(f"TEXT_SPRITE_CALLS: {function.name}: a store or a call before the block of its "
                                 "entries")


def _replace(function, block, plan, entry, screen_bit):
    """The block's stores of the entries as the call's effects, the pointers moved on after the last call."""
    label = f"{block.label:06X}" if isinstance(block.label, int) else str(block.label)
    character = ir.Temp(f"t{label}_text_character", 16)
    place = ir.Reg(entry["place"], 32)
    taken = set().union(*(indexes for _first, indexes in plan.values()))
    firsts = {first: register for register, (first, _indexes) in plan.items()}
    statements = [ir.SetTemp(character, _trunc(ir.Reg(entry["character"], 32)))]
    for index, statement in enumerate(block.statements):
        if index in firsts:
            register = firsts[index]
            bit = ir.Temp(f"t{label}_text_screen_bit_{register}", 16)
            statements.append(ir.SetTemp(bit, ir.Load(screen_bit, 16)))
            statements.append(ir.Effect(entry["call"], (ir.Reg(register, 32), _trunc(place),
                                                        _trunc(ir.Op("shr", (place, ir.Const(16, 32)), 32)),
                                                        character, _trunc(ir.Reg(entry["palette"], 32)), bit)))
            if index == max(firsts):
                # (the pointers move on together after the last call: nothing between reads them)
                statements += [ir.SetReg(moved, ir.Op("add", (ir.Reg(moved, 32), ir.Const(RECORD_SIZE, 32)), 32))
                               for moved in sorted(plan)]
        if index not in taken:
            statements.append(statement)
    block.statements[:] = statements


def emit(writer, statement):
    """The C of a call the rewrite made: the entry as the pointer to a record of the board's arrays the C keeps (not
    the board's address it stands for), the values as 16-bit stores print them."""
    entry, y, x, character, palette, bit = statement.args
    text = writer.expr(entry)
    found = writer.kept_node(entry) if writer.walks else None
    kinds = {block[2] for block in memory.board_record_arrays()} if memory.BOARD_RECORD_ARRAYS else set()
    if found is None or found[1] not in kinds or text != f"address_of({found[0]})":
        raise SystemExit(f"TEXT_SPRITE_CALLS: {writer.function.name}: {statement.name}'s entry is {text}, no pointer "
                         "to a record of the board's arrays the C keeps")
    values = ", ".join(_halfword_text(writer, arg) for arg in (y, x, character, palette, bit))
    return [f"{statement.name}({found[0]}, {values});"]


def _halfword_text(writer, value):
    """The C of a 16-bit argument: a value of a wider variable or expression says the cut with a cast (as
    FunctionWriter.stored does a store's)."""
    text = writer.exact(value)
    inner = value
    while isinstance(inner, ir.Op) and inner.name in ("fits", "trunc", "zext"):
        inner = inner.args[0]
    if isinstance(inner, ir.Reg):
        width = writer.widths.get(writer.register_read(inner)[0], 32)
    else:
        width = inner.bits
    if width > 16 and not text.startswith("(uint16_t)"):
        text = f"(uint16_t)({text})"
    return text
