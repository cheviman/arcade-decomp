"""A function that takes a record's members instead of a pointer to it (memory.SPLIT_RECORD_PARAMS, step 9, v9g).

The option is a function's name -> the register of the parameter that points at a record ({"draw_text": 19}). The
decompiler prints such a function with the pointer and its callers cast their own records to the callee's structure;
with the option the function takes the record's members as values, its body reads the members by name, and each caller
passes its own record's members.

What is checked (each stops the decompile): the callee's parameter really is a pointer to a record whose structure the
layouts know, with members; a caller's variable really is a pointer to a record that walks no further, and has at each
of the callee's member offsets a member of the same type (its own name: the name entry's letters); the callee's body
uses the pointer only through its members, none of which is a name of its own already, takes the address of none of
them and writes none (the values are copies now); and since the values are read at the call now, the callee reads its
record before anything that could change it, a store, a move or a call, on every path (loops included), and reads
something of it. After the C, each function of the option must have been split and must be called by a function that
passes its members."""
import re

from v60 import ir

from . import memory
from . import pointers

taken = set()    # (function name) the rule split: check_used
passed = set()   # (callee name) a caller passed its members to: check_used


def refuse(text):
    raise SystemExit(f"SPLIT_RECORD_PARAMS: {text}")


def param_struct(emitter, entry):
    """The structure name of the record the split parameter of the function at 'entry' points at, or None."""
    name = emitter.names.get(entry)
    register = memory.SPLIT_RECORD_PARAMS.get(name)
    if register is None:
        return None
    struct = emitter.param_structs.get(entry, {}).get(register)
    if struct is None:
        refuse(f"{name}: R{register} is no parameter that points at a record")
    return struct


def members(emitter, struct):
    """(offset, member name, C type text, is_array) of the structure's members, sorted by offset."""
    names = emitter.layouts.names[struct]
    fields = emitter.layouts.fields[struct]
    signed = emitter.layouts.signed[struct]
    found = []
    for offset in sorted(names):
        member = names[offset]
        if member.startswith("unk_"):
            continue    # (the layouts name the fields the decompiler cannot type)
        element = pointers.FIELD_ARRAYS.get((struct, offset))
        if element is None:
            found.append((offset, member, f"{'int' if signed[offset] else 'uint'}{fields[offset]}_t", False))
        else:
            found.append((offset, member, f"uint{element[0]}_t", True))
    if not found:
        refuse(f"{struct}: no members")
    return found


def parameters(emitter, entry, register):
    """The parameter texts that replace the pointer of the function at 'entry': a member by value, an array by
    pointer."""
    struct = param_struct(emitter, entry)
    if struct is None:
        return []
    pointer = emitter.param_name(entry, ("r", register))    # (each named after the pointer it was and its member)
    found = []
    for _offset, member, text, is_array in members(emitter, struct):
        found.append(f"const {text} *{pointer}_{member}" if is_array else f"{text} {pointer}_{member}")
    return found


def arguments(writer, target, register, name):
    """What a caller passes for the split parameter, 'name' the C name of the caller's variable of that register."""
    callee = writer.emitter.names.get(target)
    callee_struct = param_struct(writer.emitter, target)
    if callee_struct is None:
        return None
    struct = writer.local_pointers.get(name)
    if struct is None:
        refuse(f"{writer.function.name}: passes {name} to {callee}, which is no pointer to a record")
    if name in writer.walks:
        refuse(f"{writer.function.name}: passes {callee} {name}, a pointer that walks its record")
    own = {offset: (member, text, is_array) for offset, member, text, is_array in members(writer.emitter, struct)}
    given = []
    for offset, member, text, is_array in members(writer.emitter, callee_struct):
        if offset not in own or own[offset][1:] != (text, is_array):    # (its own name: name_text's letters)
            refuse(f"{writer.function.name}: {struct} has no member like {callee_struct}'s {member} at 0x{offset:X}")
        given.append(f"{name}->{own[offset][0]}")
    passed.add(callee)
    return ", ".join(given)


def body(writer, body):
    """The callee's body lines with the reads of its record's pointer replaced by the members' names."""
    struct = param_struct(writer.emitter, writer.entry)
    if struct is None:
        return body
    register = memory.SPLIT_RECORD_PARAMS[writer.function.name]
    pointer = writer.emitter.param_name(writer.entry, ("r", register))
    check_order(writer, register, pointer)
    shape = members(writer.emitter, struct)
    text = "\n".join(body)
    for _offset, member, _type, _array in shape:
        if re.search(rf"(?<![\w.>]){re.escape(pointer)}_{re.escape(member)}\b", text):
            refuse(f"{writer.function.name}: {pointer}_{member}, its record's {member}, is a name of its own already")
        if re.search(rf"&\s*{re.escape(pointer)}\s*->{re.escape(member)}\b", text):
            refuse(f"{writer.function.name}: takes the address of its record's {member}")
        field = rf"\b{re.escape(pointer)}->{re.escape(member)}\b(\[[^]]*\]|\.\w+)*"    # (a member, its element, its part)
        assigned = rf"{field}\s*([-+*/%&|^]|<<|>>)?=(?!=)"
        stepped = rf"{field}\s*(\+\+|--)|(\+\+|--)\s*{field}"
        if re.search(assigned, text) or re.search(stepped, text):
            refuse(f"{writer.function.name}: writes its record's {member}")    # (the values are copies now)
    changed = []
    for line in body:
        for _offset, member, _type, _array in shape:
            line = re.sub(rf"\b{re.escape(pointer)}->{re.escape(member)}\b", f"{pointer}_{member}", line)
        changed.append(line)
    for line in changed:
        if re.search(rf"\b{re.escape(pointer)}\b(?!_)", line):
            refuse(f"{writer.function.name}: uses {pointer} otherwise than by its members")
    taken.add(writer.function.name)
    return changed


def reads_record(writer, node, register, pointer):
    """True if a Load node reads through the record's pointer (its address holds the register, or a copy the C names
    as the pointer)."""
    for part in ir.walk(node.address):
        if isinstance(part, ir.Reg) and (part.index == register or writer.vars.use_name(part) == pointer):
            return True
    return False


def expressions(statement):
    """Every expression of a statement (ir.walk goes into expressions only)."""
    if isinstance(statement, (ir.SetReg, ir.SetTemp, ir.SetFlag)):
        roots = [statement.value]
    elif isinstance(statement, ir.Store):
        roots = [statement.address, statement.value]
    elif isinstance(statement, ir.Effect):
        roots = list(statement.args)
    elif isinstance(statement, ir.Call):
        roots = [statement.address] if statement.address is not None else []
    else:
        roots = []
    return [node for root in roots if root is not None for node in ir.walk(root)]


def successors(block):
    """The blocks a block's end can go on to."""
    end = block.end
    found = [getattr(end, "target", None), getattr(end, "otherwise", None)]
    found += list(getattr(end, "cases", {}).values()) if isinstance(end, ir.Switch) else []
    return [target for target in found if isinstance(target, int)]


def check_order(writer, register, pointer):
    """The callee reads its record before anything is stored or called: no read in a block after a store or a call
    there, nor in a block that one with a store or a call can lead to (a loop's included)."""
    blocks = writer.function.blocks
    reading, writing = set(), set()
    for address, block in blocks.items():
        written = False
        for statement in block.statements:
            if any(isinstance(node, ir.Load) and reads_record(writer, node, register, pointer)
                   for node in expressions(statement)):
                if written:
                    refuse(f"{writer.function.name}: reads its record after a store or a call")
                reading.add(address)
            if isinstance(statement, (ir.Store, ir.Effect, ir.Call)):
                written = True    # (a store, a move or a call: it may change the record)
        if written:
            writing.add(address)
    seen, stack = set(), [target for address in writing for target in successors(blocks[address])]
    while stack:
        address = stack.pop()
        if address in seen or address not in blocks:
            continue
        seen.add(address)
        stack += successors(blocks[address])
    if seen & reading:
        refuse(f"{writer.function.name}: reads its record after a store or a call")
    if not reading:
        refuse(f"{writer.function.name}: reads nothing of its record")    # (the check would hold for nothing)


def check_options():
    """Stops where memory.SPLIT_RECORD_PARAMS is not of its shape (before the C)."""
    if not isinstance(memory.SPLIT_RECORD_PARAMS, dict) or not all(
            isinstance(name, str) and isinstance(register, int) and not isinstance(register, bool)
            and 0 <= register < 29 for name, register in memory.SPLIT_RECORD_PARAMS.items()):
        raise SystemExit("SPLIT_RECORD_PARAMS: a function's name -> the register of its parameter that points at a "
                         "record")


def check_used():
    """Stops where a function of memory.SPLIT_RECORD_PARAMS had nothing the rule took (after the C)."""
    for name in sorted(memory.SPLIT_RECORD_PARAMS):
        if name not in taken:
            refuse(f"{name}, a function of SPLIT_RECORD_PARAMS, has nothing the rule takes")
        if name not in passed:
            refuse(f"{name} of SPLIT_RECORD_PARAMS is called by no function that passes its members")
