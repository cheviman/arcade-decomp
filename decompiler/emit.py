"""
Name:        emit.py
Description: writes the decompiled functions as C: one C function per V60 function, registers as C
             variables, results through pointers
Version:     0.3.1
Created:     11-10-2026
Modified:    23-12-2026
Author:      Sebastian Toyos

Every function becomes "void name(parameters)", or returns the one value it hands back. Its parameters
are the values it takes (signatures.py), by value, then a pointer for each result: the function copies
the caller's value in when it starts and out when it returns, so a result it leaves alone on some path
keeps the caller's value, as the register did. Parameters and results take the names symbols.txt gives
them ("param" lines), and the callers' variables that go in or come back take the same names. The
context registers are global variables; the other registers, the flags, the stack slots and the
temporaries are local variables (variables.py), named for what they hold where something says it. A
function that reads its own return address (it hands it to a new object as the code to run next) takes
it as a parameter, and every call passes the address after the call, which is a constant. Calls
through memory slots and interrupts go through call_code(), which finds the C function for a V60
address in a table (game/support.h); a call through a table of code is a switch on the index, one call
per entry, and an entry that is only a jump to another function calls that one.

Memory is named as much as symbols.txt allows: variables, tables, fields of the game's structures (with
the family views of each object type), board registers; an access that covers several of them at once
is written per field where it means the same (a constant stored, the same fields copied, a test that
they are all 0), and bit operations on part of a field on the field that holds them. Addresses the code
uses as values print as NAME_ADDRESS, TEXT_CELL(column, row) or a place in one of the board's memories.
The control flow is the tree of structure.py; every value is computed at its V60 width, with the casts
that make the C exact on any compiler.
"""
import bisect
import re

from v60 import ir

from . import bit_fields
from . import cpu
from . import cprint
from . import dataflow
from . import floats
from . import memory
from . import pointers
from . import signatures
from . import structure
from . import variables

class EmitError(Exception):
    pass


def register_name(index):
    return cpu.current.register_names.get(index, f"r{index}")


def flag_name(flag):
    return cpu.current.flag_names[flag]


def inherited_flag_names(built, found, flow, given, live_after):
    """{(entry, flag): name}: the names symbols.txt's 'flag' lines give ('given'), and for a function with none the one
    every call that writes the flag there gives (its callees' flag: what the carry a routine hands back says, "found",
    "done"), of the calls whose flag something reads after them ('live_after': a sound queued drops its carry), when
    no other statement of it writes the flag; until none changes, so that a name goes up through the functions that
    only hand the flag on"""
    names = dict(given)
    flags = sorted({flag for _, flag in given})
    writers = {}
    for entry, function in built.items():
        for flag in flags:
            calls, other = [], False
            for block in function.blocks.values():
                for statement in block.statements + [block.end]:
                    if isinstance(statement, ir.SetFlag) and statement.name == flag:
                        other = True
                    elif isinstance(statement, ir.Effect) and ("f", flag) in flow.statement_writes(statement):
                        other = True
                    elif isinstance(statement, (ir.Call, ir.TailCall)):
                        live = live_after.get(entry, {}).get(id(statement)) if isinstance(statement, ir.Call) else None
                        if live is not None and not any(variable[0] == "f" and variable[1] == flag
                                                        for variable in live):
                            continue    # (a flag nothing reads after the call)
                        targets = [statement.target] if statement.target is not None \
                            else list(getattr(statement, "choices", ()))
                        calls += [target for target in targets
                                  if target in found and ("f", flag) in found[target].results]
            if calls and not other:
                writers[(entry, flag)] = calls
    changed = True
    while changed:
        changed = False
        for (entry, flag), calls in writers.items():
            if (entry, flag) in names:
                continue
            said = {names.get((target, flag)) for target in calls}
            if len(said) == 1 and None not in said:
                names[(entry, flag)] = said.pop()
                changed = True
    return names


# ---- the flags the C keeps as variables (the profile's FLAG_* settings, all off by default) ----

# a flag the function takes in and hands back that it only passes on to calls by pointer ("update(&carry); ...
# *p_carry = carry;") goes straight through (update(p_carry)), with no variable of its own; so does one it only
# hands back what a call returned ("carry = update(); *p_carry = carry;" is "*p_carry = update();"). The 68000's
# (m68000/emit.py, FLAG_FORWARD)
FLAG_FORWARD = False
# a flag the function returns that every way out sets to a constant is that constant ("return 0u;"), with no variable
# (FLAG_CONSTANTS)
FLAG_CONSTANTS = False
# a flag variable that only ever appears as a result a call hands back and nothing reads is called ignored, as the
# registers' are, and a call's flag result nothing reads after it is not written to a variable (FLAG_DUMMIES)
FLAG_DUMMIES = False
# a flag variable whose every value is the one flag of a call that symbols.txt's 'flag' lines name (or the names the
# callees of that give theirs) takes that name (FLAG_CALL_NAMES)
FLAG_CALL_NAMES = False

# the results a function hands back through pointers work through the pointer, with no copy of their own to write back at
# every way out ("*p_x = x; return;"), wherever that is safe (COPY_BACK_DIRECT; the profile's, off by default): a result
# the function works on more than twice for each copy (forward_results' budget), one the Z80's 8- and 16-bit registers
# hand back (the pointer is as wide as the variable), one only passed on to calls by pointer of which the function
# writes a part (the copy back of that part), and a flag the function reads (forward_flags). Never one that some call
# gives the same variable as another result, or a variable that is not a local of the caller (a global some callee may
# read itself): those keep their copy (shared_results)
COPY_BACK_DIRECT = False
# whether a variable the function itself never sets, only the call it ends in, is not written through the caller's pointer
# before that call ("*p_x = x; callee(p_x);" with nothing in x): the call writes it, or no caller reads it; False by default
UNSET_NOT_COPIED = False
# which of the results of a function that has several is its return value, {its address: the result} (the profile's
# RETURNED_RESULTS, none by default: all of them go through pointers)
RETURNED_RESULTS = {}
# whether a register symbols.txt names as a parameter or a result of a function gives that name to the function's variables
# in it with none of their own, where the register is no longer either (the profile's PARAM_NAMES_STAY, off by default)
PARAM_NAMES_STAY = False

CONTROL_KEYWORDS = ("while", "for", "do", "switch", "goto", "case", "default")


def flag_uses(lines, name, functions):
    """How a flag variable is used in 'lines' (the function's C past its declarations): (outs, returned, writes,
    reads), the callees whose result it is given to ("callee(..., &carry)"), the callees that return it ("carry =
    callee(...);"), the statements that set it any other way, and the places that read it. A callee that is no
    function ('functions': their names) counts as a write."""
    word = re.compile(rf"(?<![\w.>]){re.escape(name)}\b")
    outs, returned, writes, reads = [], [], 0, 0
    for line in lines:
        for found in word.finditer(line):
            start = found.start()
            if start > 0 and line[start - 1] == "&" and (start < 2 or line[start - 2] != "&"):
                callee = enclosing_call(line, start - 1)
                if callee in functions:
                    outs.append(callee)
                else:
                    writes += 1
                continue
            if line[:start].strip() == "":
                assign = re.match(r"\s*(?:[-+*/&|^]|<<|>>)?= ", line[found.end():])
                if assign is not None:
                    called = re.match(r"\s*= (\w+)\(", line[found.end():])
                    if called is not None and called.group(1) in functions:
                        returned.append(called.group(1))
                    else:
                        writes += 1
                    continue
            reads += 1
    return outs, returned, writes, reads


def enclosing_call(line, position):
    """The name of the function whose arguments the character at 'position' of 'line' is in, or None."""
    depth = 0
    for index in range(position - 1, -1, -1):
        char = line[index]
        if char == ")":
            depth += 1
        elif char == "(":
            if depth == 0:
                found = re.search(r"(\w+)\s*$", line[:index])
                return found.group(1) if found is not None else None
            depth -= 1
    return None


def free_name(name, taken):
    """'name', or 'name_2', 'name_3'... if 'taken' (a set of words) has it already."""
    found, number = name, 1
    while found in taken:
        number += 1
        found = f"{name}_{number}"
    return found


CONSTANT_TEXT = re.compile(r"(?:0x[0-9A-Fa-f]+|\d+)u?")


def constant_returns(body, name):
    """'body' (the lines of a function that returns the flag variable 'name', past its declarations; the variable
    starts at 0) with each "return NAME;" the constant that reaches it, and the assignments of constants to NAME
    taken out, when every return has one value for sure and nothing else reads or sets the variable; else the
    same lines. The C of the structurer is regular: one statement to a line, bodies in braces on a line of their
    own at the indent of their if, or one statement a tab deeper, so that it is read as that, with no loops,
    jumps or switches."""
    word = re.compile(rf"(?<![\w.>]){re.escape(name)}\b")
    if any(re.match(r"\t*(?:" + "|".join(CONTROL_KEYWORDS) + r")\b|\t*\w+:$", line) for line in body):
        return body
    returns = {}
    sets = []
    count = len(body)

    def indent(index):
        line = body[index]
        return len(line) - len(line.lstrip("\t"))

    class Unknown(Exception):
        pass

    def one(index, level, states):
        """One statement at 'level' from line 'index': the line after it, the values NAME may hold after it
        (a frozenset of numbers and None for what is not one; empty where every way out of it returns)"""
        line = body[index].strip()
        if line.startswith("if ("):
            return branch(index, level, states)
        if line in ("{", "}") or line.startswith("else") or line.startswith("/*"):
            raise Unknown
        found = re.fullmatch(rf"{re.escape(name)} = (.*);", line)
        if found is not None:
            sets.append(index)
            value = found.group(1)
            return index + 1, frozenset([f"{int(value.rstrip('u'), 0)}u" if CONSTANT_TEXT.fullmatch(value) else None])
        if line == f"return {name};":
            returns[index] = states
            return index + 1, frozenset()
        if line.startswith("return"):
            if word.search(line):
                raise Unknown
            return index + 1, frozenset()
        if word.search(line):
            raise Unknown
        return index + 1, states

    def block(index, level, states):
        """Statements at 'level' until one at a lesser level or a closing brace"""
        while index < count and indent(index) >= level and body[index].strip() != "}":
            index, states = one(index, level, states)
        return index, states

    def part(index, level, states):
        """A body of an if or an else that starts at line 'index' (the statement after the header's line)"""
        if index < count and body[index] == "\t" * level + "{":
            index, after = block(index + 1, level + 1, states)
            if index >= count or body[index] != "\t" * level + "}":
                raise Unknown
            return index + 1, after
        if index >= count or indent(index) != level + 1:
            raise Unknown
        return one(index, level + 1, states)

    def branch(index, level, states):
        """An if (or an 'else if' of its chain) at line 'index', its else if it has one"""
        index, taken = part(index + 1, level, states)
        after = taken
        if index < count and indent(index) == level and body[index].strip() == "else":
            index, other = part(index + 1, level, states)
            return index, after | other
        if index < count and indent(index) == level and body[index].strip().startswith("else if ("):
            index, other = branch(index, level, states)    # (the rest of the chain, an if of its own)
            return index, after | other
        return index, after | states

    try:
        end, states = block(0, 1, frozenset(["0u"]))
        if end != count and any(body[position].strip() != "}" for position in range(end, count)):
            return body
    except Unknown:
        return body
    if any(len(found) != 1 or None in found for found in returns.values()) or not returns:
        return body
    if sum(len(word.findall(line)) for line in body) != len(sets) + len(returns):
        return body
    out = []    # (the line, and the place it had in 'body')
    for index, line in enumerate(body):
        if index in returns:
            out.append((line.replace(f"return {name};", f"return {next(iter(returns[index]))};"), index))
        elif index not in sets:
            out.append((line, index))
        elif index > 0 and indent(index - 1) < indent(index) and body[index - 1].strip() != "{":
            return body    # (the only statement of an if: taking it out would leave the if without a body)
    # a block of braces that had more statements keeps them only for more than one: the C's own style
    result = []
    position = 0
    while position < len(out):
        line, place = out[position]
        pad = line[:len(line) - len(line.lstrip("\t"))]
        if line.strip() == "{" and position + 1 < len(out) and out[position + 1][0].strip() == "}" \
                and out[position + 1][1] - place > 1:
            return body    # (a block with nothing left)
        if line.strip() == "{" and position + 2 < len(out) and out[position + 2][0] == pad + "}" \
                and out[position + 2][1] - place > 2 and not out[position + 1][0].lstrip("\t").startswith(
                    ("if ", "else", "{", "}", "/*")):
            result.append(out[position + 1][0])    # (the statement alone, where the braces were)
            position += 3
            continue
        result.append(line)
        position += 1
    return result


def register_bits(index):
    return cpu.current.register_bits.get(index, 32)
PSW_INTERRUPTS = 1 << 18    # the processor status bit that lets interrupts in
# the registers that hold the object a function of a family runs on when it starts (own_object): the V60 games'
# object loop keeps it in R20 and R23; a CPU frontend whose games keep it elsewhere sets its own
OWN_OBJECT_REGISTERS = (20, 23)
# whether a function that hands back a value and ends in a block every way out of which returns (a switch on a state,
# each case returning, or the ifs around such switches) says that its end is never reached ("unreachable();",
# game/support.h): the compiler would take it for a way out with no value. Off by default; the 68000's (m68000/emit.py,
# the profile's UNREACHABLE_ENDS)
UNREACHABLE_ENDS = False
# whether a switch on the address of the code a table of the program's data holds (a call or a jump through a table of
# handlers, which the data decides) names each case after the function it runs (case NAME_ADDRESS:) rather than its
# address: off by default; the 68000's (m68000/emit.py, the profile's NAMED_CODE_CASES)
NAMED_CODE_CASES = False
# a constant that is an address inside a table of the program's data, past its start, prints as NAME_ADDRESS + 0xN
# (the profile's NAMED_TABLE_INTERIORS, off by default: a number)
NAMED_TABLE_INTERIORS = False
# whether a number widened into a field's address (an index, a signed word, "(A4,D4.w)") leaves its variable no
# pointer, whatever else the function does with it: off by default; the 68000's (m68000/emit.py, SIGNED_OFFSETS)
INDEXES_NOT_POINTERS = False
# the structure whose fields a family of functions names its own way (symbols.txt "scoped" lines), and that a function
# of a family runs on in OWN_OBJECT_REGISTERS: the games' objects; another program's (a sound driver's channels) gives
# its own
FAMILY_STRUCT = "object"
# whether that object, kept on the function's own stack and put back from there into a register, is still the one it
# runs on (own_object): off, a register is only while copies of it hold it (the V60's and the 68000's)
OWN_THROUGH_STACK = False
# words of C and of the runtime (game/support.h) a local variable must not be called
GLOBAL_WORDS = set("""auto break case char const continue default do double else enum extern float for goto if
inline int long register restrict return short signed sizeof static struct switch typedef union unsigned void
volatile while bool true false main psw ram rom entry_point return_address carry zero negative overflow
LINKED IN_PAGE OBJECT PLAYER RAM8 RAM16 RAM32 ROM8 ROM16 ROM32 AS8 AS16 AS32 AT8 AT16 AT32 s32_board game_code
interrupts_on interrupts_off divide_s8 divide_s16 divide_s32 divide_u8 divide_u16 divide_u32 remainder_s8
remainder_s16 remainder_s32 remainder_u8 remainder_u16 remainder_u32 shift_by shift_signed_by rotate_by
rotate_with_carry_by byte_swap32 mem_read8 mem_read16 mem_read32 mem_write8 mem_write16 mem_write32
call_code unknown_code invalid_jump breakpoint invalid_operand frame_wait take_interrupts frame_end halt move_string game_trace game_trace_block
GAME_VARIABLES PLAYER_BLOCK WORK_RAM VIDEO_RAM SPRITE_RAM SPRITE_CONTROL PALETTE_RAM MIXER_REGISTERS SOUND_RAM IO_PORTS
INTERRUPT_CONTROL RANDOM_GENERATOR TEXT_LAYER TEXT_CELL RAM8S RAM16S RAM32S ROM8S ROM16S ROM32S move_bytes move_halfwords move_bytes_backward
move_halfwords_backward set_bytes set_halfwords move_bits_down move_bits_up search_bits_up search_bytes divx_pair
divux_pair""".split())


# the board's memories, as game/support.h names them (addresses the code computes into them)
REGIONS = [(0x300000, 0x320000, "VIDEO_RAM"), (0x400000, 0x420000, "SPRITE_RAM"),
           (0x500000, 0x500010, "SPRITE_CONTROL"), (0x600000, 0x610000, "PALETTE_RAM"),
           (0x610000, 0x620000, "MIXER_REGISTERS"), (0x700000, 0x702000, "SOUND_RAM"), (0xC00000, 0xC00080, "IO_PORTS"),
           (0xD00000, 0xD00010, "INTERRUPT_CONTROL"), (0xD80000, 0xD80010, "RANDOM_GENERATOR")]
BOARD_MEMORIES = {0x200000} | {start for start, _, _ in REGIONS}    # where the board's memories start
# whether a constant the code stores into a field symbols.txt types as a number, or compares with one, is a number
# whatever its value (an object's x, 0x13C00, is no address of the program's, though the program has data there):
# off, only how the code works the constant out says so (numbers()); the 68000's game profile turns it on
NUMBERS_BY_FIELD = False
COMPARISONS = ("eq", "ne", "lt", "le", "ult", "ule")
# whether a parameter or result symbols.txt gives no name takes one from what the function does with it, as a local
# does (FunctionWriter.entry_hints: the structure its fields are read through, or the name the functions it only
# passes the value on to give it, when they all agree; the driver works them out before the C is written, the
# 68000's m68000/decompile.py): off, the register's
PARAMS_BY_USE = False
# whether a variable nothing else names takes the name of the one field of a structure its values are stored into
# (OBJECT(object)->move_time = move_time): off, the register's
NAMES_BY_STORES = False
# whether a parameter nothing else names takes the name of the variables every caller passes in it, when they all
# have one and agree (PARAMS_BY_USE's last way): off, it does not
PARAMS_FROM_CALLERS = False
# {(address of a structure at a fixed address, a function's name or the start of its names): the family whose fields
# those functions read at that address}; none by default
INSTANCE_FAMILIES_BY_FUNCTION = {}
# whether a variable nothing else names takes the name of the one field of a structure it is compared with: off, not
NAMES_BY_COMPARISONS = False
# the instructions that count a loop down (the 68000's dbcc, from its driver): the variable they write is the loop's
# count, COUNTER_NAME; none by default
COUNTER_SITES = frozenset()
COUNTER_NAME = "count"
# whether a value the function only stores as it is, besides passing it on, still takes the name the calls it is passed
# to give it (fm_effect_02_pitch = pitch; set_fm_pitch(pitch, channel)): off, a store is a read of the function's own,
# which says more than the calls' names (passed_name)
NAMES_PAST_STORES = False
CONSTANT_PASSED = ("constant",)    # (passed_names: a constant passed in a register, which says nothing of its name)


def value_name(value):
    """C name of a signature value: ("r", n) or ("f", name)."""
    return register_name(value[1]) if value[0] == "r" else flag_name(value[1])


def ordered(values):
    return sorted(values, key=lambda value: (0, value[1]) if value[0] == "r" else (1, cpu.current.flags.index(value[1])))


def label_name(label):
    """L_0012AB for a block at that address; L_start_002FF1, L_exit_00C755_2... for the ones the
    decompiler makes."""
    if isinstance(label, tuple):
        return "L_" + "_".join(label_name(part)[2:] if isinstance(part, tuple)
                               else f"{part:06X}" if isinstance(part, int) else str(part) for part in label)
    return f"L_{label:06X}"


def variable_order(name):
    """r2 before r2_2 before r10, then the ones named for what they hold."""
    register, _, number = name[1:].partition("_")
    if name.startswith("r") and register.isdigit() and (not number or number.isdigit()):
        return 0, int(register), int(number or 1), ""
    return 1, 0, 0, name


def label_order(label):
    return (1, label[1], label[0]) if isinstance(label, tuple) else (0, label, "")


def reads_return_address(function):
    for block in function.blocks.values():
        for statement in block.statements + [block.end]:
            for expression in ir.statement_expressions(statement):
                for node in ir.walk(expression):
                    if isinstance(node, ir.Stack) and node.offset == 0:
                        return True
    return False


def stride_of(offset):
    """(index, stride) when 'offset' is index * stride: x + x * 2 is 3x, x + x is 2x."""
    if isinstance(offset, ir.Op):
        name, args = offset.name, offset.args
        if name == "add" and args[0] == args[1]:
            return args[0], 2
        if name == "add" and isinstance(args[1], ir.Op) and args[1].name == "mul" and args[1].args[0] == args[0] \
                and isinstance(args[1].args[1], ir.Const):
            return args[0], args[1].args[1].value + 1
        if name == "mul" and isinstance(args[1], ir.Const):
            return args[0], args[1].value
        if name == "shl" and isinstance(args[1], ir.Const):
            return args[0], 1 << args[1].value
    return None


def widened_stride(offset):
    """(index, stride) for an offset worked out at a narrower width and widened (the 68000's "(A0,D0.w)" of a
    byte shifted left by 2 in a word: zext(shl(zext(byte), 2))), when the narrow product cannot overflow: the
    index widened the same way, or None (WIDENED_INDEXES)."""
    if not (WIDENED_INDEXES and isinstance(offset, ir.Op) and offset.name in ("zext", "sext", "fits")):
        return None
    inner = offset.args[0] if offset.name != "fits" else offset.args[0]
    found = stride_of(inner) if isinstance(inner, ir.Op) else None
    if found is None:
        return None
    index, stride = found
    source = index
    signed = offset.name == "sext"
    while isinstance(source, ir.Op) and source.name in (("sext",) if signed else ("zext", "fits")):
        source = source.args[0]
    narrow = getattr(source, "bits", 32)
    if narrow > 8 or stride > 8 or (signed and source is index):
        return None    # (a byte times at most 8 fits the 16 bits it was worked out in)
    widen = ir.sext if signed else ir.zext
    return widen(source, offset.bits), stride


# whether switch_index takes an index worked out narrower and widened (widened_stride): the 68000's (m68000/decompile.py)
WIDENED_INDEXES = False
# whether a store over several named variables writes 0 to those whose bytes lie above a value widened from fewer bits
# (the Konami CPU's STD of a byte with A 0: unk_48F0 = 0u, not (uint8_t)(b >> 8u)); off, the shifted value
NARROW_STORE_PARTS = False
# whether a call whose flag nothing reads after it is written as the call alone, as one whose register nothing reads
# is (the Konami CPU's sound queue hands back its carry, which 337 callers drop: queue_sound(command), not carry =
# queue_sound(command)); off, the flag is assigned
DEAD_FLAG_RESULTS = False


# the bases of tables of code the program reads with a negative index too, set by the decompiler (the 68000's, the
# profile's SIGNED_CODE_TABLES): a switch on the index has only the cases from 0 on, and an entry before the base that
# is one after it as well would have its number there and lose the negative one, so theirs is on the address read
SIGNED_TABLES = frozenset()


# the tables of 16-bit code addresses a jump reads, {base: (first entry, count)}, and a function that reads the program's
# memory a word at a time (the Z80's, z80/indexes.py: the profile's SOUND_INDEXED_JUMPS); none by default
WORD_TABLES = None
WORD_READER = None

# whether a jump to base + the signed word read from table + index (the 68000's "adda.w (A0,D1.w), A0", "jmp (A0)": a table
# of how far from it each routine is) is a switch on that index, in bytes as the program keeps it; False by default
OFFSET_TABLES = False
# whether a switch on an address of code is on the expression that reads it, where nothing else in the C needs it (with
# CHECKED_JUMPS the default does), and not on a variable set just before; False by default
PLAIN_SWITCHES = False


def offset_table_index(value, keys, read32):
    """For a jump to base + the signed word at table + index: (the index, {case address: [index numbers]}), as
    switch_index; or None (OFFSET_TABLES)."""
    if not (isinstance(value, ir.Op) and value.name == "add"):
        return None
    left, right = value.args
    base, offset = (left, right) if isinstance(left, ir.Const) else (right, left)
    if not (isinstance(base, ir.Const) and isinstance(offset, ir.Op) and offset.name == "sext"
            and isinstance(offset.args[0], ir.Load) and offset.args[0].bits == 16):
        return None
    address = offset.args[0].address
    if not (isinstance(address, ir.Op) and address.name == "add"):
        return None
    left, right = address.args
    table, index = (left, right) if isinstance(left, ir.Const) else (right, left)
    if not isinstance(table, ir.Const) or isinstance(index, ir.Const):
        return None
    numbers = {key: [] for key in keys}
    for number in range(0, 1024, 2):
        word = read32((table.value & 0xFFFFFF) + number) >> 16
        target = (base.value + word - ((word & 0x8000) << 1)) & 0xFFFFFF
        if target not in numbers:
            break
        numbers[target].append(number)
    return (index, numbers) if all(numbers.values()) else None


def word_switch_index(value, keys):
    """For a jump to a 16-bit code address read from base + index * 2 of one of WORD_TABLES: (the index, {case
    address: [index numbers]}), as switch_index; or None."""
    address = value.address
    if not (isinstance(address, ir.Op) and address.name == "add"):
        return None
    left, right = address.args
    base, offset = (left, right) if isinstance(left, ir.Const) else (right, left)
    if not isinstance(base, ir.Const) or base.value not in WORD_TABLES:
        return None
    found = stride_of(offset)
    if found is None or found[1] != 2:
        return None
    first, count = WORD_TABLES[base.value]
    numbers = {key: [] for key in keys}
    for number in range(first, count):
        target = WORD_READER(base.value + number * 2)
        if target in numbers:
            numbers[target].append(number)
    if all(numbers.values()):
        return found[0], numbers
    return None


def switch_index(value, keys, read32):
    """For a jump through a table: (the index the table is read with, {case address: [index numbers]}),
    or None. Two kinds of table: code at base + index * stride (a run of branches), and code addresses
    read from base + index * 4 (read32 reads the program ROM)."""
    if WORD_TABLES and isinstance(value, ir.Load) and value.bits == 16:
        return word_switch_index(value, keys)
    if OFFSET_TABLES:
        found = offset_table_index(value, keys, read32)
        if found is not None:
            return found
    if isinstance(value, ir.Op) and value.name == "add":
        left, right = value.args
        base, offset = (left, right) if isinstance(left, ir.Const) else (right, left)
        if isinstance(base, ir.Const):
            found = stride_of(offset)
            if found is not None:
                index, stride = found
                numbers = {}
                for key in keys:
                    distance = key - (base.value & 0xFFFFFF)
                    if distance < 0 or distance % stride:
                        return None
                    numbers[key] = [distance // stride]
                return index, numbers
    if isinstance(value, ir.Load) and value.bits == 32:
        address = value.address
        if isinstance(address, ir.Op) and address.name == "add":
            left, right = address.args
            base, offset = (left, right) if isinstance(left, ir.Const) else (right, left)
            if isinstance(base, ir.Const) and (base.value & 0xFFFFFF) in SIGNED_TABLES:
                return None
            found = (stride_of(offset) or widened_stride(offset)) if isinstance(base, ir.Const) else None
            if found is None and WIDENED_INDEXES and isinstance(base, ir.Const) and not isinstance(offset, ir.Const):
                # (an offset in bytes the code works out on its own: the switch is on it, its cases the offsets of
                # the table's entries)
                numbers = {key: [] for key in keys}
                for number in range(1024):
                    target = read32((base.value & 0xFFFFFF) + number * 4) & 0xFFFFFF
                    if target not in numbers:
                        break
                    numbers[target].append(number * 4)
                if all(numbers.values()):
                    return offset, numbers
            if found is not None and found[1] == 4:
                index, _ = found
                numbers = {key: [] for key in keys}
                for number in range(1024):
                    target = read32((base.value & 0xFFFFFF) + number * 4) & 0xFFFFFF
                    if target not in numbers:
                        break
                    numbers[target].append(number)
                if all(numbers.values()):
                    return index, numbers
    return None


# A jump through a table the original does not check the index of: the C's switch has the cases the table
# holds and no default, as the original's own source would (an index past the table is a jump the game
# never makes). A build for the checks (decompile.py --checks) has one, which stops the program with the
# address the original would have jumped to.
CHECKED_JUMPS = False


def checked_default(pad, target):
    """The lines of a switch's default for a jump past its table: none, or the check (CHECKED_JUMPS)."""
    if not CHECKED_JUMPS:
        return []
    return [pad + "default:", pad + f"\t{cpu.current.invalid_jump}({target});"]


def largest_value(node):
    """The largest value 'node' can have, from its own bits: a number, a read as wide as it is, a mask, a
    shift, a cut, a sum; None when nothing bounds it below its width."""
    width = (1 << getattr(node, "bits", 32)) - 1 if getattr(node, "bits", 32) <= 64 else None
    if isinstance(node, ir.Const):
        return node.value
    if isinstance(node, ir.Load):
        return width
    if isinstance(node, ir.Op):
        if node.name in ("zext", "fits", "trunc"):
            inner = largest_value(node.args[0])
            return min(inner, width) if inner is not None else width
        if node.name == "and":
            bounds = [largest_value(arg) for arg in node.args]
            known = [bound for bound in bounds if bound is not None]
            return min(known) if known else width
        if node.name == "shr" and isinstance(node.args[1], ir.Const):
            inner = largest_value(node.args[0])
            return inner >> node.args[1].value if inner is not None else None
        if node.name in ("or", "xor"):
            bounds = [largest_value(arg) for arg in node.args]
            if None not in bounds:
                return min((1 << max(bound.bit_length() for bound in bounds)) - 1, width)
        if node.name == "add":
            bounds = [largest_value(arg) for arg in node.args]
            if None not in bounds and sum(bounds) <= width:
                return sum(bounds)
    return None


def offset_switch(value, keys):
    """For code at base + offset with an offset that is no index times a stride: (the offset, {case address:
    its offset}), or None."""
    if isinstance(value, ir.Op) and value.name == "add":
        left, right = value.args
        base, offset = (left, right) if isinstance(left, ir.Const) else (right, left)
        if isinstance(base, ir.Const) and not isinstance(offset, ir.Const):
            start = base.value & 0xFFFFFF
            if all(key >= start for key in keys):
                return offset, {key: key - start for key in keys}
    return None


class Names:
    """How the printer spells the variables of one function."""

    def __init__(self, writer):
        self.writer = writer

    def float_kind(self, node):
        return self.writer.float_kind(node)

    def register(self, index):
        return self.writer.use(("r", index))

    def register_node(self, node):
        """(C name, bits of the variable) for a register an expression reads."""
        return self.writer.register_read(node)

    def flag(self, name):
        return self.writer.use(("f", name))

    def control(self, name):
        return self.writer.control(name)

    def temp(self, temp):
        return self.writer.temp_name(temp), temp.bits

    def slot(self, node):
        return self.writer.slot_name(node), (32 if node.offset == 0 else self.writer.slot_bits(node))

    def pointer(self, node):
        """True if 'node' reads a variable the function reads fields through (FunctionWriter.typed_bases)."""
        return isinstance(node, ir.Reg) and self.writer.register_read(node)[0] in self.writer.pointer_names

    def link(self, load):
        """True if 'load' reads a field or variable that holds the low half of an object's address."""
        field = self.writer.fields.get(id(load))
        if field is not None and field[0] in pointers.STRUCTS:
            family = self.writer.field_family(field)
            found = pointers.SCOPED_TARGETS.get((field[0], family, field[1])) if family is not None else None
            if found is None:
                found = pointers.TARGETS.get((field[0], field[1]))
        elif isinstance(load.address, ir.Const):
            found = pointers.TARGETS.get(("global", load.address.value & 0xFFFFFF))
        else:
            found = None
        return found is not None and found[1] == 16

    def memory(self, load):
        """(C text, signed) for memory with a name, or None. A read of several fields' bytes at once is
        those fields put together (composed_read)."""
        found = self.writer.memory(load.address, load.bits, id(load))
        if found is not None and found[0].startswith(("AS", "AT")) and cprint.part_read(found[0]) is None:
            composed = self.writer.composed_read(load.address, load.bits, id(load))
            if composed is not None:
                return composed, False
        return found[:2] if found is not None else None

    def board_register(self, address):
        """Name of the board register at a constant address, or None."""
        return self.writer.emitter.memory.register(address)

    def device_register(self, address):
        """Name of the register of a device at a constant address (io_read8...), or None."""
        return self.writer.emitter.memory.device(address)


class Printer(cprint.Printer):
    def __init__(self, writer):
        super().__init__(Names(writer))
        self.writer = writer

    def constant_name(self, node):
        return self.writer.rom_address_name(node)

    def number_name(self, node):
        named = self.writer.emitter.constants.get((self.writer.function.name, node.value))
        if named is not None and "(" in named and id(node) in self.bit_operands():
            return None     # a macro of the runtime's is a place (a screen's edge), never a mask or a shift
        if named is not None:
            self.writer.emitter.constants_used.add((self.writer.function.name, node.value))
        return named

    def bit_operands(self):
        """ids of the constants the function masks, combines or shifts with (and, or, xor, shifts)"""
        found = getattr(self.writer, "_bit_operands", None)
        if found is None:
            found = {id(arg) for block in self.writer.function.blocks.values()
                     for statement in block.statements + [block.end]
                     for expression in ir.statement_expressions(statement) for node in ir.walk(expression)
                     if isinstance(node, ir.Op) and node.name in ("and", "or", "xor", "shl", "shr", "sar")
                     for arg in node.args if isinstance(arg, ir.Const)}
            self.writer._bit_operands = found
        return found

    def window(self, node):
        """An unsigned test of a 16-bit value against a range a window line names (x - a < b, x < b, x >= b
        and the like: a <= x < a + b or outside it), as the runtime's macro: MACRO(x, ...) or !MACRO(x, ...);
        None when it is not one."""
        windows = self.writer.emitter.windows
        if not windows or node.name not in ("ult", "ule") or node.args[0].bits != 16:
            return None
        left, right = node.args
        inside = isinstance(right, ir.Const) and not isinstance(left, ir.Const)
        if not inside and not (isinstance(left, ir.Const) and not isinstance(right, ir.Const)):
            return None
        value, limit = (left, right) if inside else (right, left)
        start = 0
        if isinstance(value, ir.Op) and value.name == "sub" and isinstance(value.args[1], ir.Const) \
                and not isinstance(value.args[0], ir.Const):
            value, start = value.args[0], value.args[1].value & 0xFFFF
        # x < b: b values from a; x <= b: b + 1 of them; b < x: outside b + 1 of them; b <= x: outside b
        count = (limit.value & 0xFFFF) + ((node.name == "ule") == inside)
        found = windows.get((self.writer.function.name, start, start + count))
        if found is None:
            return None
        self.writer.emitter.windows_used.add((self.writer.function.name, start, start + count))
        macro, arguments = found
        text = f"{macro}({', '.join([self.exact(value).text] + list(arguments))})"
        return cprint.Value(text if inside else f"!{text}", cprint.PRIMARY if inside else cprint.UNARY, True, "int")

    def emit(self, node):
        if isinstance(node, ir.Const):
            named = self.number_name(node)
            if named is not None:
                # a number the function uses, by its name (symbols.txt constant lines); a macro of the runtime's,
                # NAME(ARGS), is an int
                return cprint.Value(named, cprint.PRIMARY, True,
                                    "int" if "(" in named else "u64" if node.bits == 64 else "u32")
        if isinstance(node, ir.Op):
            framed = self.window(node)
            if framed is not None:
                return framed
        if isinstance(node, ir.Op) and node.name == "stack_address":
            raise EmitError(f"{self.writer.function.name}: a stack address is used as a value")
        if isinstance(node, ir.EntryPoint):
            return cprint.Value("entry_point", cprint.PRIMARY, True, "u32")
        if isinstance(node, ir.Op) and node.name in ("eq", "ne") and node.args[1] == ir.Const(0, node.args[1].bits):
            test = self.writer.bit_test(node.args[0]) or self.writer.all_zero(node.args[0])
            if test is not None:
                return cprint.Value(f"({test}) {'==' if node.name == 'eq' else '!='} 0u", cprint.EQUALITY, True, "int")
        if isinstance(node, ir.Const) and node.bits == cpu.current.address_bits and id(node) not in self.writer.numbers():
            if node.value in self.writer.emitter.code_addresses and id(node) not in self.writer.sum_operands():
                # the address of code the program stores in a slot (an object's handler): its name
                return cprint.Value(self.writer.emitter.code_addresses[node.value], cprint.PRIMARY, True, "u32")
            named = self.writer.emitter.address_text(node.value)
            if named is not None:
                return cprint.Value(named[0], named[1], True, "u32")
            if 0x10000 <= node.value < 0x200000 and node.value & 0xFFFF and id(node) not in self.writer.sum_operands() \
                    or 0x100000 <= node.value < 0x200000 and node.value & 0xFFFF:
                near = self.writer.emitter.label_before(node.value) \
                    if id(node) in self.writer.sum_operands() else None
                if near is None and id(node) not in self.writer.sum_operands():
                    near = self.writer.emitter.table_interior(node.value)
                if near is not None:
                    # a table's address plus a few bytes, plus an index: the bytes into the data label
                    return cprint.Value(f"{near[0]}_ADDRESS + 0x{near[1]:X}u", cprint.ADD, True, "u32")
                # an address in the ROM nothing names yet
                self.writer.emitter.raw_addresses.setdefault(node.value, set()).add(self.writer.function.name)
            elif node.value in self.writer.emitter.referenced and id(node) not in self.writer.sum_operands():
                # an address below 0x10000 an instruction names (absolute or PC-relative): a few bytes into a
                # piece of data (a text's characters past its place), or one nothing names yet (in a sum, as
                # above 0x10000, a table of branches the code jumps into is no value of its own)
                near = self.writer.emitter.label_before(node.value) or self.writer.emitter.table_interior(node.value)
                if near is not None:
                    return cprint.Value(f"{near[0]}_ADDRESS + 0x{near[1]:X}u", cprint.ADD, True, "u32")
                self.writer.emitter.raw_addresses.setdefault(node.value, set()).add(self.writer.function.name)
        return super().emit(node)


SELF_ASSIGNMENT = re.compile(r"([A-Za-z_][A-Za-z0-9_]*) = \1;")
# a temporary of one instruction's (tADDR_N_hint), or of a Z80 pair's value it writes (pADDR_N_pair,
# tools/z80/pairs.py): "local" lines name them tN and pN
TEMP_SPOT = re.compile(r"([tp])([0-9A-F]{4,6})_(\d+)_\w+")
REPEAT_MINIMUM = 8    # a group of statements written this many times in a row or more becomes a loop (rerolled)


def rerolled(lines):
    """Runs of one group of simple statements written again and again (the sound driver's 256 LDI in a row)
    as a counted loop: the same statements, run the same number of times."""
    def simple(line):
        return line.endswith(";") and not line.startswith(("return", "goto", "break", "continue", "for ", "if "))
    found = []
    position = 0
    while position < len(lines):
        best = None
        for size in range(1, 9):
            group = lines[position:position + size]
            if len(group) < size or not all(simple(line) for line in group):
                break
            count = 1
            while lines[position + count * size:position + (count + 1) * size] == group:
                count += 1
            if count >= REPEAT_MINIMUM and (best is None or count * size > best[0] * best[1]):
                best = (count, size)
        if best is None:
            found.append(lines[position])
            position += 1
            continue
        count, size = best
        found += [f"for (uint32_t repeat = 0; repeat < {count}u; repeat++)", "{"]
        found += ["\t" + line for line in lines[position:position + size]] + ["}"]
        position += count * size
    return found


ASSIGNED = re.compile(r"([A-Za-z_]\w*) (?:[-+*/%&|^]|<<|>>)?= ")
TEMP_NAME = re.compile(r"Temp\(name='([^']+)'")


def renumbered(head, body, local_name, given=frozenset()):
    """A local variable the C numbered (move_destination_63) because others had its name, which the function
    no longer has (a run rerolled into a loop keeps one group's): its name, in place (the declarations in
    'head', the lines of 'body'). A name symbols.txt gives as it is ('given': a label's, a local line's,
    release_note_screen_1) is no number of the C's."""
    words = re.compile(r"(?<![\w.>])[A-Za-z_]\w*")
    used = set(words.findall("\n".join(head + body)))
    declared = [name for line in head if line.startswith("\t") and not line.startswith("\t/*")
                for name in re.findall(r"([A-Za-z_]\w*) = ", line)]
    for name in sorted(declared, key=lambda found: (len(found), found)):
        found = re.fullmatch(r"(\w+)_(\d+)", name)
        if found is None or name in given or found.group(1) in used or local_name(found.group(1)) is None:
            continue
        base = found.group(1)
        pattern = re.compile(rf"(?<![\w.>]){re.escape(name)}\b")
        for lines in (head, body):
            lines[:] = [pattern.sub(base, line) for line in lines]
        used.add(base)
        used.discard(name)


def group_key(statements):
    """What a group of statements does, its temporaries named by their order in it (an instruction's are
    named after its address: t0109B4_2_operand), so that one instruction's group is equal to the next's."""
    names = {}

    def canonical(found):
        names.setdefault(found.group(1), f"T{len(names)}")
        return f"Temp(name='{names[found.group(1)]}'"
    return [TEMP_NAME.sub(canonical, repr(statement)) for statement in statements]


def same_group_text(texts, position, size, count):
    """True when the C of 'count' groups of 'size' statements from 'position' ('texts': each statement's lines)
    is one group's, but for the names of the variables each group sets before it reads them."""
    def group_lines(start):
        return [line for index in range(start, start + size) for line in texts[index]]

    def assigned(lines):
        names = []
        for line in lines:
            found = ASSIGNED.match(line)
            if found is not None and found.group(1) not in names:
                names.append(found.group(1))
        return names

    def fresh(lines, name):
        """True when the group sets 'name' (a plain assignment) before anything in it reads it."""
        word = re.compile(rf"\b{re.escape(name)}\b")
        for line in lines:
            if word.search(line):
                return line.startswith(f"{name} = ") and not word.search(line[len(name) + 3:])
        return False

    first = group_lines(position)
    if not first:
        return False
    first_names = assigned(first)
    for number in range(1, count):
        other = group_lines(position + number * size)
        other_names = assigned(other)
        if len(other) != len(first) or len(other_names) != len(first_names):
            return False
        mapping = {name: first_name for name, first_name in zip(other_names, first_names) if name != first_name}
        if any(not fresh(other, name) or not fresh(first, first_name) for name, first_name in mapping.items()):
            return False
        if mapping:
            renaming = re.compile(r"\b(" + "|".join(map(re.escape, mapping)) + r")\b")
            other = [renaming.sub(lambda found: mapping[found.group(1)], line) for line in other]
        if other != first:
            return False
    return True


def shared_results(texts):
    """For the C of every function ('texts': its text by anything), the result pointers of each function
    that some call of it gives the same variable as another one ("wait_for_frame(&ignored, &ignored, ...)",
    or a pointer it was itself given twice): {function name: {"p_released", ...}}."""
    params = {}
    for text in texts:
        # (a definition something else replaces reads "void BOARD_ORIGINAL(name)(...)")
        for match in re.finditer(r"^\w[\w ]*?(?:\b[A-Z]+_ORIGINAL\((\w+)\)|\b(\w+))\(([^)\n]*)\)\n\{", text, re.M):
            params[match.group(1) or match.group(2)] = [part.split()[-1].lstrip("*")
                                                        for part in match.group(3).split(", ") if part != "void"]
    shared = {}
    for text in texts:
        own = own_variables(text) if COPY_BACK_DIRECT else None
        for match in re.finditer(r"\b(\w+)\(", text):
            names = params.get(match.group(1))
            if not names:
                continue
            arguments, depth, start, index = [], 0, match.end(), match.end()
            while index < len(text):
                char = text[index]
                if char == "(":
                    depth += 1
                elif char == ")":
                    if depth == 0:
                        arguments.append(text[start:index].strip())
                        break
                    depth -= 1
                elif char == "," and depth == 0:
                    arguments.append(text[start:index].strip())
                    start = index + 1
                index += 1
            if len(arguments) != len(names):
                continue    # (the definition itself, or a prototype)
            pointers = [argument for argument in arguments if re.fullmatch(r"&\w+|p_\w+", argument)]
            for argument, name in zip(arguments, names):
                if argument in pointers and pointers.count(argument) > 1 and name.startswith("p_"):
                    shared.setdefault(match.group(1), set()).add(name)
                elif own is not None and name.startswith("p_") and indented(text, match.start()) \
                        and argument.lstrip("&") not in own:
                    # (the address of something that is not a variable of the caller's: a global, a field, an
                    # element; what the callee writes through it is seen by whatever else reads that)
                    shared.setdefault(match.group(1), set()).add(name)
    return shared


def indented(text, position):
    """True if the line 'position' of 'text' is on starts with a tab: a call in a body, not a definition, a prototype
    or a comment."""
    return text.startswith("\t", text.rfind("\n", 0, position) + 1)


def own_variables(text):
    """The names a function's text declares as its own: its parameters, and its variables ('uint32_t a = 0, b;')."""
    names = set()
    head = re.search(r"^\w[\w ]*?(?:\b[A-Z]+_ORIGINAL\(\w+\)|\b\w+)\(([^)\n]*)\)\n\{", text, re.M)
    if head:
        names |= {part.split()[-1].lstrip("*") for part in head.group(1).split(", ") if part != "void"}
    for line in re.findall(r"^\t(?:u?int\d+_t|bool|float|double) ([^\n]*);$", text, re.M):
        names |= {part.split(" = ")[0].lstrip("*").split("[")[0] for part in line.split(", ")}
    return names


def through_pointer(line, name, param):
    """'line' with the variable 'name' read and set through the result pointer p_'param': &name is the
    pointer, name is *p_param ((*p_param)++, (*p_param)->...)."""
    def replace(match):
        if match.group(1):
            return f"p_{param}"
        after = line[match.end():]
        text = f"(*p_{param})" if after.startswith(("++", "--", "[", "->", ".")) else f"*p_{param}"
        return " " + text if line[:match.start()].endswith(("/", "*")) else text
    return re.sub(rf"(&)?(?<![\w.>]){name}\b", replace, line)


def comment_lines(text, width=105):
    """'text' as a /* */ block of lines at most 'width' wide, the lines after the first indented to its text."""
    lines, line = [], "/*"
    for word in text.split():
        if len(line) + 1 + len(word) > width and line.strip() not in ("/*", ""):
            lines.append(line)
            line = "  "
        line += " " + word
    lines.append(line + " */")
    return lines


# places of the program's data whose number the code holds as a number and never as their address: written as they are (the
# profile's PLAIN_NUMBERS, none by default)
PLAIN_NUMBERS = frozenset()
# what a control variable says, by the label of the code it leads to: the "control L_0012A4 NAME" lines of the names' file
# (load_control_names); none by default, and it is called as the label
CONTROL_NAMES = {}


def load_control_names(path):
    """Takes the names' file's "control" lines into CONTROL_NAMES."""
    CONTROL_NAMES.clear()
    for number, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
        parts = line.split("#", 1)[0].split()
        if parts and parts[0] == "control":
            if len(parts) != 3 or not parts[2].isidentifier():
                raise SystemExit(f"{path.name}:{number}: expected 'control LABEL NAME'")
            CONTROL_NAMES[parts[1]] = parts[2]


CONTROL_MARK = "\x01"    # around a control variable's name while the body is written (name_controls)
CONTROL_PATTERN = "\x01([^\x01]*)\x01"


class FunctionWriter:
    def __init__(self, emitter, function, after, fields=None, live_in=frozenset()):
        self.emitter = emitter
        self.fields = fields or {}       # pointers.py: memory accesses that are fields of a structure
        self.function = function
        self.entry = function.entry
        self.signature = emitter.signatures[function.entry]
        self.after = after
        self.printer = Printer(self)
        self.temps = {}
        self.temp_bits = {}
        self.slots = {}
        self.slot_widths = {}
        self.signed_pieces = {}    # C of the fields and variables tiling() found -> signed
        self.used = set()
        self.referenced = set()
        self.extra = 0
        self.controls = {}         # control variable of gotos.py -> its C name (control)
        self.forwarded = set()     # variables of results whose caller's pointer goes straight on (forward_results)
        self.not_copied = set()    # results some way out of the function does not copy back (copy_out)
        # (FLAG_CALL_NAMES, FLAG_DUMMIES) whether the flag each call hands back is read after it, by (the callee's entry,
        # the flag), one answer for each call written (note_flag_call), and the flag variables the function declares
        self.flag_calls = {}
        self.flag_locals = []
        self.written = None        # the body as the tree gives it, before forward_results (write)
        self.returned = emitter.returned(function.entry)
        self.results = emitter.by_pointer(function.entry)
        self.params = emitter.by_value(function.entry)
        self.has_results = bool(self.results) or self.returned is not None
        self.current = None
        entry_registers = {value[1] for value in self.params + self.results if value[0] == "r"}
        # the object family this function belongs to (symbols.txt scoped fields), and where the registers
        # still point at the object its code runs on
        self.family = emitter.family_of(function.entry, FAMILY_STRUCT)
        self.global_family = emitter.global_family_of(function.entry)
        self.own = self.own_object()
        entry_names = {value[1]: emitter.param_name(function.entry, value)
                       for value in self.params + self.results if value[0] == "r"}
        # symbols.txt's names for locals, by the instruction that writes them ("local" lines)
        self.chosen = {(spot, value): name for (entry, spot, value), name in emitter.local_names.items()
                       if entry == function.entry and emitter.local_name(name) is not None}
        self.chosen.update(self.emitter.local_sites_free())
        self.vars = variables.Variables(function, emitter.context, self.call_registers, self.end_registers,
                                        entry_registers, after, live_in, self.local_hint,
                                        {register: name for register, name in entry_names.items()
                                         if name != register_name(register)},
                                        {key: name for key, name in self.chosen.items() if key[1][0] == "r"},
                                        self.really_reads, self.fresh_outputs, emitter.split_webs,
                                        self.passes_only, self.reads_input, self.scratch_context,
                                        self.context_effects,
                                        {index: emitter.context_name(index) for index in self.scratch_context},
                                        self.returned_value,
                                        {register: name for (entry, register), name in emitter.param_names.items()
                                         if entry == function.entry and emitter.local_name(name) is not None}
                                        if PARAM_NAMES_STAY else None)
        self.widths = self.vars.declarations()
        self.pointer_names = self.typed_bases()
        # (and the parameters symbols.txt says point at a structure, though the function only puts an address
        # together from them: start_sequence's player, a field of which is IN_PAGE(player, 0x1Bu))
        self.pointer_names |= {self.vars.entry_name(index) for index in emitter.param_pointers.get(function.entry, ())
                               if self.vars.entry_live(index)}
        self.handled = self.handler_families()
        emitter.param_widths[function.entry] = {
            value[1]: self.widths.get(self.vars.entry_name(value[1]) or "", 32)
            for value in self.params if value[0] == "r"}

    def typed_bases(self):
        """The C names of the variables the function reads fields through (the base of an access that is a
        field of a structure), and of those any other memory access starts from (its address, or the
        register it adds a number or an index to): pointers, whatever else their webs hold."""
        names = set()
        for block in self.function.blocks.values():
            for statement in block.statements + [block.end]:
                addresses = [statement.address] if isinstance(statement, ir.Store) and id(statement) in self.fields \
                    else []
                others = [statement.address] if isinstance(statement, ir.Store) and id(statement) not in self.fields \
                    else []
                for expression in ir.statement_expressions(statement):
                    addresses += [node.address for node in ir.walk(expression)
                                  if isinstance(node, ir.Load) and id(node) in self.fields]
                    others += [node.address for node in ir.walk(expression)
                               if isinstance(node, ir.Load) and id(node) not in self.fields]
                for address in addresses:
                    # (with INDEXES_NOT_POINTERS, not a number widened into the address: the player times 8 a
                    # record of the players is reached by, PLAYER(PLAYER_ADDRESS(0) + (int16_t)offset))
                    widened = {id(inner) for node in ir.walk(address) if INDEXES_NOT_POINTERS
                               and isinstance(node, ir.Op) and node.name in ("sext", "zext")
                               for inner in ir.walk(node.args[0])}
                    for node in ir.walk(address):
                        if isinstance(node, ir.Reg) and id(node) not in widened:
                            names.add(self.register_read(node)[0])
                for address in others:
                    base = address.args if isinstance(address, ir.Op) and address.name == "add" else (address,)
                    for node in base:
                        if isinstance(node, ir.Reg) and node.bits == cpu.current.address_bits:
                            names.add(self.register_read(node)[0])
        return names

    def statement_reading(self, node):
        """id of the statement or block end whose expressions hold 'node' (the one being written when the
        node is in none)."""
        if not hasattr(self, "_readers"):
            self._readers = {}
            for block in self.function.blocks.values():
                for statement in block.statements + [block.end]:
                    for expression in ir.statement_expressions(statement):
                        for inner in ir.walk(expression):
                            self._readers.setdefault(id(inner), id(statement))
        return self._readers.get(id(node), id(self.current))

    def handler_families(self):
        """{definition: family} for the objects this function gives a handler of some family (a spawner
        setting up the object it made): their fields are that family's. An object is what one assignment
        puts in a register (variables.py's definitions, and context_reaching's for the registers the whole
        program shares: the new object a spawner makes current_object), so that one variable may hold a saw
        blade and then the sparks it throws. A handler of no family says nothing (group_leader_wait after
        group_leader_move); handlers of two families, no family."""
        conflict = object()
        found = {}
        for block in self.function.blocks.values():
            for statement in block.statements:
                hit = self.fields.get(id(statement))
                if not isinstance(statement, ir.Store) or hit is None or hit[:2] != ("object", dataflow.handler_slot()) \
                        or not isinstance(hit[2], ir.Reg) or hit[3] or not isinstance(statement.value, ir.Const):
                    continue
                target = self.emitter.names.get(statement.value.value & 0xFFFFFF)
                family = self.emitter.family_of(statement.value.value & 0xFFFFFF, "object") if target else None
                if family is None:
                    continue
                for definition in self.reaching(hit[2]):
                    found[definition] = family if found.get(definition, family) == family else conflict
        return {definition: family for definition, family in found.items() if family is not conflict}

    def reaching(self, node):
        """The definitions that reach register node 'node': variables.py's, or context_reaching's for a
        register the whole program shares."""
        if node.index in self.emitter.context:
            return self.context_reaching().get(id(node), frozenset())
        return self.vars.uses.get(id(node), frozenset()) if hasattr(self, "vars") else frozenset()

    def context_reaching(self):
        """{id(register node): the definitions that reach it} for the registers the whole program shares
        (global variables in C, which variables.py leaves alone): assignments, calls that may change the
        register, ("entry", n)."""
        if hasattr(self, "_context_reaching"):
            return self._context_reaching
        context = set(self.emitter.context)
        uses = {}

        def step(statement, state, record):
            if record:
                for expression in ir.statement_expressions(statement):
                    for node in ir.walk(expression):
                        if isinstance(node, ir.Reg) and node.index in context:
                            uses[id(node)] = state.get(node.index, frozenset())
            if isinstance(statement, ir.SetReg) and statement.index in context:
                state[statement.index] = frozenset([("def", id(statement))])
            elif isinstance(statement, (ir.Call, ir.Effect)):
                for variable in self.emitter.flow.statement_writes(statement):
                    if variable[0] == "r" and variable[1] in context:
                        state[variable[1]] = frozenset([("def", id(statement))])

        blocks = self.function.blocks
        start = {self.function.entry: {index: frozenset([("entry", index)]) for index in context}}
        pending = [self.function.entry]
        while pending:
            label = pending.pop()
            state = dict(start[label])
            for statement in blocks[label].statements:
                step(statement, state, False)
            for successor in blocks[label].successors():
                old = start.get(successor)
                merged = dict(state) if old is None else \
                    {index: old.get(index, frozenset()) | state.get(index, frozenset()) for index in context}
                if merged != old:
                    start[successor] = merged
                    pending.append(successor)
        for label, state in start.items():
            state = dict(state)
            for statement in blocks[label].statements + [blocks[label].end]:
                step(statement, state, True)
        self._context_reaching = uses
        return uses

    def field_family(self, field, statement=None):
        """The family whose scoped fields an access through a pointer reads ('field': pointers.py's note of
        the access): the function's own for its object or the family of the handler it gives the object
        (family_through), else the family symbols.txt says the pointer leads to (object.eggman_scene); None
        if none."""
        struct, _, base, base_offset, family = field[:5]
        found = self.family_through(base, statement) if not base_offset and struct == FAMILY_STRUCT else None
        if found is None and family is None and INSTANCE_FAMILIES_BY_FUNCTION and isinstance(base, ir.Const):
            # (a structure at a fixed address that is of a family in some functions only: TMNT's object 12 is the
            # profile's picture in the attract's profiles, object 40 the van in the car street's exit)
            name = self.emitter.names.get(self.entry, "")
            for (address, prefix), named in INSTANCE_FAMILIES_BY_FUNCTION.items():
                if base.value & 0xFFFFFF == address and (name == prefix or name.startswith(prefix + "_")):
                    return named
        return found if found is not None else family

    def family_through(self, base, statement=None):
        """The family whose fields an access through register node 'base' (in 'statement', the one being
        written by default) reads: the function's own for its object, or the family of the handler the
        function gives the object; None if none."""
        if not isinstance(base, ir.Reg):
            return None
        # the statement the register is read in (a condition is written apart from the block it ends)
        where = id(statement) if statement is not None else self.statement_reading(base)
        if self.family is not None and base.index in self.own.get(where, frozenset()):
            return self.family
        if not getattr(self, "handled", None):
            return None
        # the family of the handler given to the object every definition that reaches here puts there
        families = {self.handled.get(definition) for definition in self.reaching(base)}
        return families.pop() if len(families) == 1 else None

    # ---- registers: the variables of variables.py ----

    @property
    def scratch_context(self):
        """The context registers the game uses as scratch (signatures.SCRATCH_CONTEXT): variables.py makes
        locals of their webs that carry nothing between functions."""
        return set(signatures.SCRATCH_CONTEXT) & set(self.emitter.context)

    def context_effects(self, statement):
        """(the scratch context registers a call or an effect reads, or may leave partly as they were; those
        it may write), as the data flow has them: the callee's, a memory slot's code all of them, the
        interrupt handlers' where an effect lets them in."""
        scratch = self.scratch_context
        flow = self.emitter.flow
        if isinstance(statement, ir.Call):
            reads, writes, always = flow.call_effect(statement)
        elif isinstance(statement, ir.TailCall):
            reads, writes, always = flow.combine([statement.target])
        elif isinstance(statement, ir.Effect):
            reads, writes, always = flow.effect(statement)
        else:
            return set(), set()
        written = {variable[1] for variable in writes if variable[0] == "r" and variable[1] in scratch}
        read = {variable[1] for variable in reads if variable[0] == "r" and variable[1] in scratch}
        partly = {index for index in written if not dataflow.register_parts(index, dataflow.FULL) <= set(always)}
        return read | partly, written

    def returned_value(self, statement):
        """{the register a call hands back as the value of the C function it calls (every function it may
        call returns it so): the bits of that value}; empty for the rest (results through pointers, calls
        through slots)."""
        if not isinstance(statement, ir.Call) or statement.slot is not None:
            return {}
        targets = [statement.target & 0xFFFFFF] if statement.target is not None else list(statement.choices)
        found, bits = None, 0
        for target in targets:
            target = self.emitter.resolve(target)[0]
            if target not in self.emitter.signatures:
                return {}
            returned = self.emitter.returned(target)
            if returned is None or returned[0] != "r" or found not in (None, returned[1]):
                return {}
            found = returned[1]
            bits = max(bits, self.emitter.result_bits.get(target, register_bits(found)))
        return {found: bits} if found is not None else {}

    def call_registers(self, statement):
        """(registers a call or tail call reads as arguments, registers it hands back) in C."""
        if isinstance(statement, ir.TailCall):
            targets = [statement.target]
        elif statement.slot is not None:
            return (), ()
        elif statement.target is not None:
            targets = [statement.target & 0xFFFFFF]
        else:
            targets = list(statement.choices)
        arguments, handed = set(), set()
        for target in targets:
            target = self.emitter.resolve(target)[0]
            if target not in self.emitter.signatures:
                continue
            arguments |= {value[1] for value in self.emitter.by_value(target) if value[0] == "r"}
            handed |= {value[1] for value in self.emitter.by_pointer(target) if value[0] == "r"}
            returned = self.emitter.returned(target)
            if returned is not None and returned[0] == "r":
                handed.add(returned[1])
        return arguments, handed

    def fresh_outputs(self, statement):
        """The registers a call hands back (through pointers, or as the value it returns) that every function
        it may call writes whole on every way back and never reads: what the caller's variable held does
        not go in."""
        if isinstance(statement, ir.TailCall):
            targets = [statement.target]
        elif statement.slot is not None:
            return set()
        else:
            targets = [statement.target & 0xFFFFFF] if statement.target is not None else list(statement.choices)
        found = None
        for target in targets:
            target = self.emitter.resolve(target)[0]
            signature = self.emitter.signatures.get(target)
            summary = self.emitter.flow.summaries.get(target)
            if signature is None or summary is None:
                return set()
            zeroed = self.emitter.flow.zeroed.get(target, set())
            values = list(self.emitter.by_pointer(target))
            returned = self.emitter.returned(target)
            if returned is not None and returned not in self.emitter.by_value(target):
                values.append(returned)
            fresh = {value[1] for value in values
                     if value[0] == "r" and value not in signature.params and value not in zeroed
                     and not any(variable[0] == "r" and variable[1] == value[1] for variable in summary.reads)
                     and all(("r", value[1], part) in summary.always for part in (0, 1, 2))}
            found = fresh if found is None else found & fresh
        return found or set()

    def reads_itself(self, target, register):
        """True if a function reads the register for what it does: for what it writes to memory or calls
        (its data flow summary's base, what it reads with nothing live where it ends) or for the other
        values it hands back (their passes), not only for what it hands back in the register itself
        (allocate_object leaves R11 as it found it when no object is free)."""
        summary = self.emitter.flow.summaries.get(self.emitter.resolve(target)[0])
        if summary is None:
            return True
        reads = set(summary.base)
        for key, found in summary.passes.items():
            if key != ("r", register):
                reads |= found
        return any(variable[0] == "r" and variable[1] == register for variable in reads)

    def passes_only(self, statement, register):
        """True if a call hands the register back and every function it may call reads what it held only
        to hand it back as it was: not for what it does (reads_itself), not an input the C starts at 0."""
        if isinstance(statement, ir.TailCall):
            targets = [statement.target]
        elif statement.slot is not None:
            return False
        else:
            targets = [statement.target & 0xFFFFFF] if statement.target is not None else list(statement.choices)
        for target in targets:
            target = self.emitter.resolve(target)[0]
            signature = self.emitter.signatures.get(target)
            if signature is None or (("r", register) in signature.params and self.reads_itself(target, register)) \
                    or ("r", register) in self.emitter.flow.zeroed.get(target, set()):
                return False
        return bool(targets)

    def reads_input(self, statement, register):
        """True if what the caller's register held matters to a call that hands the register back: the
        callee reads it for itself, or some part of it this function reads afterwards may come back as it
        was (a callee that leaves it so on some way back, or one of the functions a computed call may go to
        that does not touch it): the register is live before the call, by the data flow's own rules."""
        flow = self.emitter.flow
        if isinstance(statement, ir.TailCall):
            # what is live after a tail call is what is live where the function ends
            if not hasattr(self, "_ending"):
                self._ending = {id(block.end): block for block in self.function.blocks.values()}
            block = self._ending.get(id(statement))
            live = self.after.get(("end", id(block))) if block is not None else None
            if live is None:
                return True
            _, _, always = flow.combine([statement.target])
            before = (set(live) - always) | flow.target_reads([statement.target], live)
        else:
            live = self.after.get(id(statement))
            if live is None:
                return True
            _, _, always = flow.call_effect(statement)
            before = (set(live) - always) | flow.call_reads(statement, live)
        return any(variable[0] == "r" and variable[1] == register for variable in before)

    def really_reads(self, statement, register):
        """True if 'statement' reads the register for what it does: a call or tail call that takes it as a
        parameter it reads for what it does (reads_itself), the function's end (or a tail call) handing it
        back as the function's result, an effect. A call that only hands the register back, where it may
        leave it as it was, does not."""
        if isinstance(statement, (ir.Return, ir.InterruptReturn)) or not isinstance(statement, (ir.Call, ir.TailCall)):
            return True
        if isinstance(statement, ir.TailCall) and register in self.end_registers(ir.Return()):
            return True
        if isinstance(statement, ir.TailCall):
            targets = [statement.target]
        elif statement.slot is not None:
            return False
        elif statement.target is not None:
            targets = [statement.target & 0xFFFFFF]
        else:
            targets = list(statement.choices)
        for target in targets:
            signature = self.emitter.signatures.get(self.emitter.resolve(target)[0])
            if signature is not None and ("r", register) in signature.params and self.reads_itself(target, register):
                return True
        return False

    def end_registers(self, end):
        """Registers a block end reads: the function's results, and a tail call's arguments and results."""
        own = {value[1] for value in self.results if value[0] == "r"}
        if self.returned is not None and self.returned[0] == "r":
            own.add(self.returned[1])
        if isinstance(end, ir.TailCall):
            arguments, handed = self.call_registers(end)
            return own | arguments | handed
        if isinstance(end, ir.Return):
            return own
        return set()

    def register_read(self, node):
        if node.index in self.emitter.context and node.index not in self.scratch_context:
            return self.emitter.context_name(node.index), 32
        name = self.vars.use_name(node) or cpu.variable_name(node.index)
        return name, self.widths.get(name, 32)

    def float_kinds(self):
        """{C name of a variable, or "temp " and a temporary's IR name: "f64"} for those that hold
        floating-point values (floats.py): a double, as the floating-point unit's registers."""
        if getattr(self, "_float_kinds", None) is not None:
            return self._float_kinds
        floating = getattr(cpu.current, "float_registers", ())
        kinds = self._float_kinds = {}
        saved = self.current
        changed = True
        while changed:
            changed = False
            for block in self.function.blocks.values():
                for statement in block.statements:
                    self.current = statement
                    if isinstance(statement, ir.SetReg) and statement.index in floating:
                        name = self.register_set(statement.index)
                    elif isinstance(statement, ir.SetTemp) and (floats.is_float(statement.value)
                                                                or self.float_kind(statement.value)):
                        name = "temp " + statement.temp.name
                    else:
                        continue
                    if kinds.get(name) != "f64":
                        kinds[name] = "f64"     # the floating-point unit's registers are doubles (floats.py)
                        changed = True
        self.current = saved
        return kinds

    def float_kind(self, node):
        """"f32" or "f64" for a register or temporary an expression reads that holds a floating-point
        value; None for any other."""
        kinds = self.float_kinds()
        if isinstance(node, ir.Reg):
            if node.index not in getattr(cpu.current, "float_registers", ()):
                return None
            return kinds.get(self.register_read(node)[0], "f64")
        if isinstance(node, ir.Temp):
            return kinds.get("temp " + node.name)
        return None

    def register_value(self, index):
        """The variable a call or the end of the function reads for a register."""
        if index in self.emitter.context and index not in self.scratch_context:
            return self.emitter.context_name(index)
        return self.vars.def_name(self.current, index) or self.vars.implicit_name(self.current, index) \
            or cpu.variable_name(index)

    def register_set(self, index):
        """The variable a statement writes for a register."""
        if index in self.emitter.context and index not in self.scratch_context:
            return self.emitter.context_name(index)
        return self.vars.def_name(self.current, index) or cpu.variable_name(index)

    def implicit_value(self, index):
        """The variable a call reads as an argument (before the call writes anything)."""
        if index in self.emitter.context and index not in self.scratch_context:
            return self.emitter.context_name(index)
        return self.vars.implicit_name(self.current, index) or cpu.variable_name(index)

    # ---- names ----

    def use(self, value):
        """C name of a register or flag, noting it as used."""
        if value[0] == "r" and value[1] in self.emitter.context:
            return self.emitter.context_name(value[1])
        self.used.add(value)
        return value_name(value)

    def temp_name(self, temp):
        if temp.name not in self.temps:
            named = self.chosen_temp(temp)
            if named is None:
                named = self.temp_hint(temp)
            if named is None:
                self.unnamed_temps = getattr(self, "unnamed_temps", 0) + 1
                named = f"t{self.unnamed_temps}"
            self.temps[temp.name] = named
            self.temp_bits[temp.name] = temp.bits
        return self.temps[temp.name]

    def chosen_temp(self, temp):
        """symbols.txt's name for a temporary (a "local" line with tN, or pN for a Z80 pair's value), when no
        other variable has it."""
        found = TEMP_SPOT.fullmatch(temp.name)
        if found is None:
            return None
        named = self.chosen.get((int(found.group(2), 16), f"{found.group(1)}{found.group(3)}"))
        if named is None or named in self.vars.declarations() or named in self.temps.values():
            return None
        return self.vars.unused(named)

    def variable_sites(self):
        """{C name of a local: where its values come from, as "local" lines name them}."""
        found = self.vars.variable_sites()
        for temp, name in self.temps.items():
            spot = TEMP_SPOT.fullmatch(temp)
            if spot is not None:
                found.setdefault(name, []).append((int(spot.group(2), 16), f"{spot.group(1)}{spot.group(3)}", "temp"))
        # the stack slots: by the instructions that store to them ("s" and the slot's distance below the
        # function's start)
        for offset, name in self.slots.items():
            for statement in self.slot_stores(offset):
                origin = getattr(statement, "origin", None)
                if origin is not None:
                    found.setdefault(name, []).append((origin, f"s{-offset:X}", "set"))
        return found

    def slot_stores(self, offset):
        return [statement for block in self.function.blocks.values() for statement in block.statements
                if isinstance(statement, ir.SetStack) and statement.offset == offset]

    def slot_chosen(self, offset):
        """The name symbols.txt's "local" lines give a stack slot by an instruction that stores to it, or
        None."""
        for statement in self.slot_stores(offset):
            name = self.emitter.local_sites.get((getattr(statement, "origin", None), f"s{-offset:X}"))
            if name is not None:
                return self.vars.unused(name)
        return None

    def read_field_name(self, load, statement=None):
        """The name of the whole field 'load' reads (the family's name for it when the function's own
        object is read), or None."""
        hit = self.fields.get(id(load))
        if hit is None or hit[0] not in pointers.STRUCTS:
            return None
        layouts = self.emitter.layouts
        found = layouts.lookup(hit[0], hit[1])
        exact = found == (hit[1], load.bits)
        family = self.field_family(hit, statement)
        if family is not None:
            scoped = layouts.scoped_field(hit[0], family, hit[1])
            if scoped is not None:
                if scoped[2] == hit[1] and scoped[3] == load.bits:
                    return scoped[1]
                overlay = layouts.scoped_overlay(hit[0], family, hit[1], load.bits) if scoped[2] == hit[1] else None
                if overlay is not None:
                    return overlay[0]
                if not exact or (hit[1] - scoped[2]) * 8 + load.bits <= scoped[3]:
                    return None    # a part of the family's field (field_access)
        overlay = layouts.overlay(hit[0], hit[1], load.bits)
        if overlay is not None and not exact:
            return overlay[0]
        if found is None or found[0] != hit[1]:
            for (array_struct, start), (element_bits, count) in pointers.FIELD_ARRAYS.items():
                width = element_bits // 8
                if array_struct == hit[0] and count and start < hit[1] < start + count * width \
                        and not (hit[1] - start) % width:
                    # (an element at a constant place: lcd_text_4 for lcd_text[4] and the ones after it)
                    return f"{layouts.names[hit[0]][start]}_{(hit[1] - start) // width}"
            return None
        name = layouts.names[hit[0]][found[0]]
        return None if name.startswith(("unk_", "var_")) else name

    def temp_hint(self, temp):
        """A name for a temporary that holds a field it was read from (the value before the code changes
        it: "wait_timer = OBJECT(...)->wait_timer; OBJECT(...)->wait_timer = wait_timer - 1u")."""
        if not hasattr(self, "_temp_values"):
            self._temp_values = {statement.temp.name: (statement.value, statement)
                                 for block in self.function.blocks.values()
                                 for statement in block.statements if isinstance(statement, ir.SetTemp)}
        value, statement = self._temp_values.get(temp.name, (None, None))
        while isinstance(value, ir.Op) and value.name in ("zext", "fits", "trunc", "sext"):
            value = value.args[0]
        name = self.read_field_name(value, statement) if isinstance(value, ir.Load) else None
        if name is None or self.emitter.local_name(name) is None:
            return None
        return self.vars.unused(name)

    def slot_hint(self, offset):
        """saved_NAME for a stack slot every store of which saves the same named thing (a context register,
        a variable, a field of the function's object), to put it back later; None otherwise."""
        saved = set()
        for block in self.function.blocks.values():
            for statement in block.statements:
                if not isinstance(statement, ir.SetStack) or statement.offset != offset:
                    continue
                value = statement.value
                while isinstance(value, ir.Op) and value.name in ("zext", "trunc", "fits"):
                    value = value.args[0]
                if isinstance(value, ir.Reg) and value.index in self.emitter.context:
                    saved.add(self.emitter.context_name(value.index))
                elif isinstance(value, ir.Load):
                    writing = self.current
                    self.current = statement
                    try:
                        found = self.memory(value.address, value.bits, id(value))
                    finally:
                        self.current = writing
                    text = found[0] if found is not None else None
                    match = None if text is None else re.fullmatch(r"(?:\w+\(\w+\)->(?:\w+\.)?)?(\w+)", text)
                    saved.add(match.group(1) if match else None)
                elif isinstance(value, ir.Reg) and self.emitter.saved_locals:
                    # a local variable pushed to get it back later (the Z80's PUSH HL ... POP HL)
                    writing = self.current
                    self.current = statement
                    try:
                        saved.add(self.register_read(value)[0])
                    finally:
                        self.current = writing
                else:
                    saved.add(None)
        if len(saved) != 1 or None in saved:
            return None
        name = self.vars.unused("saved_" + saved.pop())
        return self.emitter.local_name(name)

    def slot_name(self, node):
        if node.offset == 0:
            if self.entry not in self.emitter.needs_return_address:
                raise EmitError(f"{self.function.name}: reads its return address")
            return "return_address"
        if node.offset > 0:
            raise EmitError(f"{self.function.name}: reads its caller's stack at {node.offset:+d}")
        name = self.slots.get(node.offset) or self.slot_chosen(node.offset) or self.slot_hint(node.offset) \
            or f"stack_{-node.offset:X}"
        self.slots[node.offset] = name
        bits = self.slot_widths.setdefault(node.offset, node.bits)
        if bits != node.bits:
            raise EmitError(f"{self.function.name}: stack slot {node.offset} used at {bits} and {node.bits} bits")
        return name

    def slot_bits(self, node):
        return self.slot_widths.get(node.offset, node.bits)

    def memory(self, address, bits, key):
        """(C text, signed, an lvalue in work RAM) for an access of 'bits' at 'address' that has a name:
        a variable, a table, or a field of a structure the address points into ('key' finds the access
        in pointers.py's notes)."""
        if bits not in memory.TYPES:
            return None
        field = self.fields.get(key)
        if field is not None and field[0] == "table_index":
            # a table read by a register that holds a multiple of its elements' size: that element
            item = self.emitter.memory.tables.get(memory.own_copy(field[1]))
            size = bits // 8
            if item is not None and item.bits == bits and field[3] % size == 0:
                # (the register's read in this address: a copy of the code has reads of its own)
                read = next((node for node in ir.walk(address) if node == field[2]), field[2])
                register = self.printer.any(read).text
                return (f"{item.name}[{register}]" if size == 1 else f"{item.name}[{register} / {size}u]"), item.signed, False
            field = ("rom", 0, address, 0, None)
        if field is not None and field[0] == "io":
            # through a pointer into a device of the board: the bus, at the address the code works out
            return f"io_read{bits}({self.printer.any(field[2]).text})", False, False
        if field is not None and field[0] in pointers.REGIONS:
            # through a pointer into the ROM: a table with a name, or the data read straight
            named = self.emitter.memory.access(address, bits, self.exact)
            if named is not None:
                return named
            return f"{memory.ROM_MACRO}{bits}({self.printer.any(field[2]).text})", False, False
        if field is not None and field[0] == "global":
            # through a pointer to a variable: as the variable
            own = self.own_variable(field[1], bits)
            return own if own is not None else self.emitter.memory.access(field[1], bits, self.exact, indexed=True)
        if field is not None:
            text, signed = self.field_access(field, bits)
            return text, signed, True
        value = memory.constant_address(address)
        if value is not None:
            own = self.own_variable(value, bits)
            if own is not None:
                return own
        own = self.own_element(address, bits)
        if own is not None:
            return own
        return self.emitter.memory.access(address, bits, self.exact)

    def own_element(self, address, bits):
        """(C, signed, True) for an element of a table in work RAM the function's family names its own way
        ("scoped global" of the elements' type), read or written by index; None for any other access."""
        items = self.emitter.memory.scoped.get(self.global_family) if self.global_family else None
        parts = memory.based(address) if items else None
        if parts is None:
            return None
        item = items.get(parts[0])
        index = memory.element_index(parts[1], bits)
        if item is None or not item.indexed or item.bits != bits or index is None:
            return None
        return f"{item.name}[{self.exact(index)}]", item.signed, True

    def own_variable(self, address, bits):
        """(C, signed, True) for work RAM the function's family names its own way ("scoped global"): the
        variable, or the part of it a narrower access reads (AS8(tornado_kind) for its low byte); None
        when no such variable holds the whole access."""
        items = self.emitter.memory.scoped.get(self.global_family) if self.global_family else None
        if not items:
            return None
        item = items.get(address)
        if item is not None and item.bits == bits:
            return (f"{item.name}[0]" if item.indexed else item.name), item.signed, True
        overlay = self.emitter.memory.scoped_overlays.get(self.global_family, {}).get((address, bits))
        if overlay is not None:
            return overlay.name, overlay.signed, True
        for start, item in items.items():
            if start <= address and address + bits // 8 <= start + item.bits // 8 and bits < item.bits:
                name = f"{item.name}[0]" if item.indexed else item.name
                return cprint.part(bits, name, address - start, item.bits), False, True
        return None

    def family_splits(self, statement):
        """True for a store through an object of a family whose own field at that place is narrower than
        the store: the family's fields say more than a name the structure has for all those bytes (the
        timer objects' started and step, not the flags' low half)."""
        field = self.fields.get(id(statement))
        if field is None or field[0] not in pointers.STRUCTS:
            return False
        family = self.field_family(field)
        scoped = self.emitter.layouts.scoped_field(field[0], family, field[1]) if family is not None else None
        return scoped is not None and scoped[2] == field[1] and scoped[3] < statement.bits

    def split_store(self, statement):
        """A store over several named fields or variables at once, as one assignment each, when it writes
        a constant or copies the same fields from elsewhere: AS16(OBJECT(o)->sprite_offset_x) = 0xA00u is
        sprite_offset_x = 0 and sprite_offset_y = 0xA. None when the store is not that."""
        pieces = self.tiling(statement.address, statement.bits, id(statement))
        if pieces is None or len(pieces) < 2:
            return None
        value = statement.value
        while isinstance(value, ir.Op) and value.name in ("trunc", "fits") and value.bits == statement.bits:
            value = value.args[0]
        if isinstance(value, ir.Const):
            lines = []
            for start, bits, text in pieces:
                part = (value.value >> cpu.byte_shift(start, statement.bits // 8, bits // 8)) & ((1 << bits) - 1)
                signed = self.signed_pieces.get(text, False)
                lines.append(f"{text} = {cprint.signed_literal(part, bits) if signed else cprint.literal(part, bits)};")
            return lines
        if isinstance(value, ir.Load) and value.bits == statement.bits:
            sources = self.tiling(value.address, value.bits, id(value))
            if sources is not None and [piece[:2] for piece in sources] == [piece[:2] for piece in pieces]:
                return [f"{target} = {source};" for (_, _, target), (_, _, source) in zip(pieces, sources)]
        return None

    def tiling(self, address, bits, key):
        """The named fields or variables an access of 'bits' at 'address' covers exactly, one after the
        other: [(byte in the access, bits, C)], or None."""
        size = bits // 8
        pieces = []
        field = self.fields.get(key)
        if field is not None and field[0] in pointers.STRUCTS:
            struct, offset, base, base_offset, kind_family = field[:5]
            layouts = self.emitter.layouts
            family = self.field_family(field)
            element = field[6] if len(field) > 6 else None
            if element is not None:
                # an element of a field that is an array: from where that element is, by a constant number only
                width = self.array_width(struct, family, offset)
                if width is None or not isinstance(element, ir.Const):
                    return None
                offset += (element.value & 0xFFFFFFFF) * width
                field = field[:6]
            position = offset
            while position < offset + size:
                scoped = layouts.scoped_field(struct, family, position) if family else None
                if scoped is not None:
                    if scoped[2] != position:
                        return None
                    piece = scoped[3]
                else:
                    piece = layouts.fields.get(struct, {}).get(position)
                if piece is None or position + piece // 8 > offset + size:
                    return None
                text, signed = self.field_access((struct, position, base, base_offset, kind_family) + field[5:], piece)
                self.signed_pieces[text] = signed
                pieces.append((position - offset, piece, text))
                position += piece // 8
            return pieces
        start = memory.constant_address(address)
        if field is not None or start is None:
            return None
        position = start
        while position < start + size:
            piece = self.variable_at(position)
            if piece is None or position + piece[1] // 8 > start + size or memory.bus_only(position, piece[1]):
                return None
            self.signed_pieces[piece[0]] = piece[2]
            pieces.append((position - start, piece[1], piece[0]))
            position += piece[1] // 8
        return pieces

    def covering(self, address, bits, key):
        """The named fields or variables an access of 'bits' at 'address' reads or writes bytes of, one after
        the other, wholly or in part (an access that starts inside one, or runs on into the next):
        [(byte in the access, bytes, C, the field's bits, its signedness, byte in the field)], or None when
        some byte has no name."""
        size = bits // 8
        pieces = []
        field = self.fields.get(key)
        if field is not None and field[0] in pointers.STRUCTS:
            struct, offset, base, base_offset, kind_family = field[:5]
            layouts = self.emitter.layouts
            family = self.field_family(field)
            element = field[6] if len(field) > 6 else None
            if element is not None:
                # an element of a field that is an array: from where that element is, by a constant number only
                width = self.array_width(struct, family, offset)
                if width is None or not isinstance(element, ir.Const):
                    return None
                offset += (element.value & 0xFFFFFFFF) * width
                field = field[:6]
            position = offset
            while position < offset + size:
                scoped = layouts.scoped_field(struct, family, position) if family else None
                found = (scoped[2], scoped[3]) if scoped is not None else layouts.lookup(struct, position)
                if found is None:
                    return None
                start, width = found
                count = min(start + width // 8, offset + size) - position
                if position == start and count * 8 < width and (
                        layouts.overlay(struct, start, count * 8) if scoped is None
                        else layouts.scoped_overlay(struct, family, start, count * 8)) is not None:
                    width = count * 8    # the narrower name its first bytes have (sprite_frame in part_list)
                text, signed = self.field_access((struct, start, base, base_offset, kind_family) + field[5:], width)
                if text.startswith(("AS", "AT")):
                    return None
                pieces.append((position - offset, count, text, width, signed, position - start))
                position += count
            return pieces
        first = memory.constant_address(address)
        if field is not None or first is None:
            return None
        position = first
        while position < first + size:
            found = next((self.variable_at(start) + (start,) for start in range(position, position - 4, -1)
                          if self.variable_at(start) is not None
                          and start + self.variable_at(start)[1] // 8 > position), None)
            if found is None or memory.bus_only(found[3], found[1]):
                return None
            text, width, signed, start = found
            count = min(start + width // 8, first + size) - position
            pieces.append((position - first, count, text, width, signed, position - start))
            position += count
        return pieces

    def composed_read(self, address, bits, key):
        """C for a read of the bytes of several named fields or variables at once (a long over two
        halfwords, a halfword from a field's second byte on), as those fields shifted into place and ORed:
        (uint32_t)OBJECT(o)->sprite_flags | (uint32_t)OBJECT(o)->sprite_frame << 16u. None when it is not
        that."""
        pieces = self.covering(address, bits, key)
        if pieces is None or len(pieces) < 2:
            return None
        terms = []
        for position, count, text, width, signed, within in pieces:
            value = f"({cprint.UNSIGNED[width]}){text}" if signed else text
            # (where the bytes sit in the field, and where they go in the access: the CPU's byte order)
            down = cpu.byte_shift(within, width // 8, count)
            up = cpu.byte_shift(position, bits // 8, count)
            if down:
                value = f"({value} >> {down}u)"
            if count * 8 < width - down:
                value = f"({value} & 0x{(1 << count * 8) - 1:X}u)"
            if up:
                value = f"((uint32_t){value} << {up}u)"
            terms.append(value)
        return "(" + " | ".join(terms) + ")"

    def composed_store(self, statement):
        """A store over the bytes of several named fields or variables, or over a part of one, as one
        assignment each: the whole ones get their bytes of the value, the others keep the bytes the store
        does not reach. None when some byte has no name."""
        pieces = self.covering(statement.address, statement.bits, id(statement))
        if pieces is None:
            return None
        value = statement.value
        while isinstance(value, ir.Op) and value.name in ("trunc", "fits") and value.bits == statement.bits:
            value = value.args[0]
        lines = []
        if isinstance(value, ir.Const):
            text = None
        else:
            text = self.expr(value)
            if len(pieces) > 1 and not re.fullmatch(r"\w+", text):
                # (the value once, before its bytes go to their fields: named after the first of them and
                # the access, bounce_direction_halfword)
                first = re.split(r"->|\.", pieces[0][2])[-1]
                # (an array's element by its array's name and number: time_difficulty[2], time_difficulty_2)
                first = re.sub(r"\[(\w+)\]", r"_\1", first)
                # (or written NAME(index), memory.RAM_ELEMENT's: turtle_inputs(0), turtle_inputs_0)
                first = re.sub(r"\((\w+)\)$", r"_\1", first)
                temp = self.fresh(f"{first}_{ {8: 'byte', 16: 'halfword', 32: 'long'}[statement.bits] }")
                lines.append(f"{temp} = {text};")
                text = temp
        for position, count, target, width, signed, within in pieces:
            mask = (1 << count * 8) - 1
            whole = not within and count * 8 == width
            # (where the bytes go in the field, and where they come from in the value: the CPU's byte order)
            down = cpu.byte_shift(within, width // 8, count)
            up = cpu.byte_shift(position, statement.bits // 8, count)
            keep = ~(mask << down) & ((1 << width) - 1)
            # (NARROW_STORE_PARTS: bytes above a value widened from fewer bits are 0)
            narrow = NARROW_STORE_PARTS and isinstance(value, ir.Op) and value.name == "zext" \
                and up >= value.args[0].bits
            if text is None or narrow:
                part = (value.value >> up) & mask if text is None else 0
                if whole:
                    literal = cprint.signed_literal(part, width) if signed else cprint.literal(part, width)
                    lines.append(f"{target} = {literal};")
                elif part == 0:
                    lines.append(f"{target} &= 0x{keep:X}u;")
                else:
                    lines.append(f"{target} = ({target} & 0x{keep:X}u) | 0x{part << down:X}u;")
                continue
            part = text if not up else f"({text} >> {up}u)"
            if whole:
                lines.append(f"{target} = ({cprint.UNSIGNED[width]}){part};")
                continue
            shifted = f"({part} & 0x{mask:X}u)" if not down else f"(({part} & 0x{mask:X}u) << {down}u)"
            lines.append(f"{target} = ({target} & 0x{keep:X}u) | {shifted};")
        return lines

    def variable_at(self, address):
        """(C, bits, signed) of the variable that starts at a work RAM address, or of the element of an
        array that does; None if none does."""
        variables = self.emitter.memory.variables
        scoped = self.emitter.memory.scoped.get(self.global_family) if self.global_family else None
        if scoped and address in scoped:
            item = scoped[address]
            return (f"{item.name}[0]" if item.indexed else item.name), item.bits, item.signed
        memory_ = self.emitter.memory
        item = variables.get(address)
        if item is not None:
            return (memory_.indexed_text(variables, item, "0") if item.indexed else item.name), item.bits, item.signed
        for start in range(address - 1, address - 0x40, -1):
            item = variables.get(start)
            if item is None:
                continue
            if item.indexed and (address - start) % (item.bits // 8) == 0:
                return memory_.indexed_text(variables, item, str((address - start) // (item.bits // 8))), item.bits,                     item.signed
            return None
        return None

    def local_hint(self, variables, root, items):
        """A name for a local variable from what it holds: an object or a player the code reads fields
        through, else the field all its values are read from. None when nothing says."""
        if not hasattr(self, "_through"):
            # the structures each web points at, from the fields read and written through it
            self._through = {}
            for hit in self.fields.values():
                # (a run of values is no name for what walks it: the walk keeps its own)
                if hit[0] in pointers.STRUCTS and hit[0] not in pointers.ELEMENTS and isinstance(hit[2], ir.Reg):
                    for definition in variables.uses.get(id(hit[2]), ()):
                        self._through.setdefault(variables.webs.find(definition), set()).add(hit[0])
        # a player's block set from its address: by the player's number (player_2), not the order
        first, size, count = pointers.PLAYERS
        blocks = set()
        for item in items:
            statement = variables.statement_of(item[1]) if item[0] == "def" else None
            if not isinstance(statement, ir.SetReg) or not isinstance(statement.value, ir.Const) \
                    or not first <= statement.value.value < first + size * count \
                    or (statement.value.value - first) % size:
                blocks = None
                break
            blocks.add((statement.value.value - first) // size + 1)
        if blocks is not None and len(blocks) == 1:
            return self.emitter.local_name(f"player_{blocks.pop()}")
        structs = self._through.get(root, set())
        if len(structs) == 1:
            return self.emitter.local_name(next(iter(structs)))
        sources = set()
        for item in items:
            if item[0] != "def":
                sources = None
                break
            statement = variables.statement_of(item[1])
            if not isinstance(statement, ir.SetReg):
                sources = None
                break
            value = statement.value
            while isinstance(value, ir.Op) and value.name in ("zext", "fits", "trunc", "sext"):
                value = value.args[0]
            name = self.read_field_name(value, statement) if isinstance(value, ir.Load) else None
            if name is None:
                sources = None
                break
            sources.add(name)
        if sources is not None and len(sources) == 1:
            return self.emitter.local_name(sources.pop())
        passed = self.passed_name(variables, root, items)
        if passed is None and NAMES_BY_STORES:
            stored = self.stored_names(variables).get(root, set())
            if len(stored) == 1 and None not in stored:
                return self.emitter.local_name(next(iter(stored)))
        if passed is None and self.counts_loop(variables, items):
            return self.emitter.local_name(COUNTER_NAME)
        if passed is None and NAMES_BY_COMPARISONS:
            compared = self.compared_names(variables).get(root, set())
            if len(compared) == 1:
                return self.emitter.local_name(next(iter(compared)))
        return passed

    def counts_loop(self, variables, items):
        """True for a web an instruction of COUNTER_SITES writes (the 68000's dbcc: the count of a loop)."""
        if not COUNTER_SITES:
            return False
        if not hasattr(self, "_counter_defs"):
            self._counter_defs = {id(statement) for block in self.function.blocks.values()
                                  for statement in block.statements
                                  if isinstance(statement, ir.SetReg) and getattr(statement, "origin", None) in COUNTER_SITES}
        return any(item[0] == "def" and item[1] in self._counter_defs for item in items)

    def compared_names(self, variables):
        """{web: the names of the fields of structures its values are compared with} (NAMES_BY_COMPARISONS): a
        value compared with an object's screen x only is a screen x."""
        if not hasattr(self, "_compared"):
            self._compared = {}
            if not hasattr(self, "_temp_values"):
                self._temp_values = {statement.temp.name: (statement.value, statement)
                                     for block in self.function.blocks.values()
                                     for statement in block.statements if isinstance(statement, ir.SetTemp)}

            def stripped(node):
                while isinstance(node, ir.Op) and node.name in ("zext", "fits", "trunc", "sext"):
                    node = node.args[0]
                return node

            for block in self.function.blocks.values():
                for statement in block.statements + [block.end]:
                    for expression in ir.statement_expressions(statement):
                        for node in ir.walk(expression):
                            if not isinstance(node, ir.Op) or node.name not in COMPARISONS or len(node.args) != 2:
                                continue
                            for mine, other in (node.args, node.args[::-1]):
                                mine, other = stripped(mine), stripped(other)
                                if not isinstance(mine, ir.Reg):
                                    continue
                                where = statement
                                if isinstance(other, ir.Temp):
                                    other, where = self._temp_values.get(other.name, (None, None))
                                    other = stripped(other)
                                name = self.read_field_name(other, where) if isinstance(other, ir.Load) else None
                                if name is None:
                                    continue
                                for definition in variables.uses.get(id(mine), ()):
                                    self._compared.setdefault(variables.webs.find(definition), set()).add(name)
        return self._compared

    def stored_names(self, variables):
        """{web: the names of the fields its values are stored into} (NAMES_BY_STORES); None for a store of it
        anywhere else (a variable, a computed address): a web stored into one field only is what that field holds."""
        if not hasattr(self, "_stored"):
            self._stored = {}
            for block in self.function.blocks.values():
                for statement in block.statements:
                    if not isinstance(statement, ir.Store):
                        continue
                    value = statement.value
                    while isinstance(value, ir.Op) and value.name in ("zext", "fits", "trunc", "sext"):
                        value = value.args[0]
                    if not isinstance(value, ir.Reg):
                        continue
                    name = self.read_field_name(statement, statement) if id(statement) in self.fields else None
                    for definition in variables.uses.get(id(value), ()):
                        self._stored.setdefault(variables.webs.find(definition), set()).add(name)
        return self._stored

    def passed_name(self, variables, root, items):
        """The name of the parameter or result a web is passed as, or gets back from, in the calls that
        take it (symbols.txt), when they all have one and agree; also the function's own result it hands
        back. What a call hands back counts only where the function reads it, and a call that only hands
        the register back (it may leave it as it was) does not count at all: the dust offset R0 holds
        before queue_sprite_at_depth, which leaves a bucket head there that nothing reads, is no
        bucket_head."""
        if not hasattr(self, "_statement_ids"):
            self._statement_ids = {}
            for block in self.function.blocks.values():
                for statement in block.statements + [block.end]:
                    self._statement_ids[id(statement)] = statement
        found = set()
        register = root[2] if root[0] == "def" else root[1]
        definitions = set(items)
        # what the function itself does with the values says more than what it passes them on as: a web
        # its own expressions read takes no parameter's name (the tens digit build_ranking_display works
        # out is no piece_count because spawn_object_with_pieces finds it in R1 next)
        read_here = any(reaching & definitions for node, reaching in variables.uses.items()
                        if not NAMES_PAST_STORES or node not in self.stored_registers())
        # and what it puts in the register itself, more than what a call hands back in it
        own_values = any(item[0] == "entry" or not isinstance(self._statement_ids.get(item[1]), (ir.Call, ir.TailCall))
                         for item in items)
        for (statement_id, index), reaching in variables.implicit.items():
            if index != register or not reaching & definitions:
                continue
            statement = self._statement_ids.get(statement_id)
            if not self.really_reads(statement, index):
                continue    # a call that only hands the register back says nothing about what it held
            if read_here and not isinstance(statement, ir.Return):
                continue
            found |= self.names_at(statement, index)
        left = set()    # what calls that do not read the register leave in it, beside the function's own values
        for item in items:
            if item[0] != "def":
                continue
            statement = self._statement_ids.get(item[1])
            if own_values and isinstance(statement, (ir.Call, ir.TailCall)) \
                    and not self.really_reads(statement, register):
                left |= self.names_at(statement, register)
                continue
            if item in variables.read and not own_values:
                # what a call hands back, when the function reads it
                found |= self.names_at(statement, register)
        # the function's own value, and what a call leaves in the same register (boulder_roll's sound number,
        # then whatever find_floor leaves in R0): no one name for both, unless the call calls it what the rest
        # does (check_hit hands back the previous object of the list check_hits walks, as check_hits does)
        if left and left != found:
            return None
        # a call that takes it without a name for it (a value only passed on, a leftover) says nothing
        # either: the name of one call must not spread through chains of leftovers
        if None in found or len(found) != 1:
            return None
        return self.emitter.local_name(found.pop())

    def stored_registers(self):
        """The ids of the register nodes that are what a store writes, whole, and of those an assignment to the same
        register reads (NAMES_PAST_STORES): the value kept in memory as it is, or moved on from itself (pitch += step),
        which says nothing of what it is."""
        if not hasattr(self, "_stored_registers"):
            found = set()
            for block in self.function.blocks.values():
                for statement in block.statements:
                    if isinstance(statement, ir.Store):
                        value = statement.value
                        while isinstance(value, ir.Op) and value.name in ("zext", "fits", "trunc"):
                            value = value.args[0]
                        if isinstance(value, ir.Reg):
                            found.add(id(value))
                    elif isinstance(statement, ir.SetReg):
                        found |= {id(node) for node in ir.walk(statement.value)
                                  if isinstance(node, ir.Reg) and node.index == statement.index}
            self._stored_registers = found
        return self._stored_registers

    def names_at(self, statement, register):
        """Names symbols.txt gives 'register' where 'statement' passes it on: a call's parameters or
        results, a tail call's, and the function's own result at a return."""
        if isinstance(statement, ir.Return):
            if any(value[0] == "r" and value[1] == register for value in self.results) \
                    or (self.returned is not None and self.returned == ("r", register)):
                return {self.emitter.param_names.get((self.entry, register))}
            return set()
        if isinstance(statement, ir.TailCall):
            targets = [statement.target & 0xFFFFFF]
        elif isinstance(statement, ir.Call) and statement.slot is None:
            targets = [statement.target & 0xFFFFFF] if statement.target is not None else list(statement.choices)
        else:
            return set()
        return {self.emitter.param_names.get((self.emitter.resolve(target)[0], register)) for target in targets}

    def entry_hints(self):
        """{register: name} for the parameters and results symbols.txt gives no name (PARAMS_BY_USE), from what
        the function does with them: the one structure the function reads fields through it, else, for a value
        the function only passes on (its own code neither reads it nor sets it: what goes into the calls that
        take it and comes back from them), the name those functions give it, when they all have one and agree.
        The webs are the one with what the register holds at the start and, for a result, the ones that reach
        the function's end."""
        variables = self.vars
        if not hasattr(self, "_through_entry"):
            self._through_entry = {}
            for hit in self.fields.values():
                if hit[0] in pointers.STRUCTS and hit[0] not in pointers.ELEMENTS and isinstance(hit[2], ir.Reg):
                    for definition in variables.uses.get(id(hit[2]), ()):
                        self._through_entry.setdefault(variables.webs.find(definition), set()).add(hit[0])
        statements = {}
        returns = []
        for block in self.function.blocks.values():
            for statement in block.statements + [block.end]:
                statements[id(statement)] = statement
                if isinstance(statement, (ir.Return, ir.TailCall)):
                    returns.append(statement)
        members = {}
        for item in list(variables.webs.parent):
            members.setdefault(variables.webs.find(item), []).append(item)
        result_registers = {value[1] for value in self.results if value[0] == "r"}
        found = {}
        for value in self.params + self.results:
            if value[0] != "r" or value[1] in found:
                continue
            register = value[1]
            roots = set()
            if ("entry", register) in variables.webs.parent:
                roots.add(variables.webs.find(("entry", register)))
            if register in result_registers:
                for statement in returns:
                    for definition in variables.implicit.get((id(statement), register), ()):
                        roots.add(variables.webs.find(definition))
            items = [item for root in roots for item in members.get(root, [root])]
            if not items:
                continue
            # (what "local" lines call its webs, when they agree: every site's name, not the first one found, which
            # would hang on the order the webs' items come in)
            chosen = {variables.chosen.get((spot, value)) for spot, value, _ in variables.sites(register, items)} - {None}
            if len(chosen) > 1 and register in result_registers:
                # (for a result, the names of what reaches the function's end, when those agree)
                ends = [definition for statement in returns
                        for definition in variables.implicit.get((id(statement), register), ())]
                chosen = {variables.chosen.get((spot, value))
                          for spot, value, _ in variables.sites(register, ends)} - {None}
            if len(chosen) == 1:
                found[register] = next(iter(chosen))
                continue
            structs = set()
            for root in roots:
                structs |= self._through_entry.get(root, set())
            if len(structs) == 1:
                name = self.emitter.local_name(next(iter(structs)))
                if name is not None:
                    found[register] = name
                continue
            if structs:
                continue
            definitions = set(items)
            if any(reaching & definitions for reaching in variables.uses.values()):
                # (its own code reads it: what it is there says more than a call's name; the one field it
                # goes into, with NAMES_BY_STORES)
                stored = set()
                for root in roots:
                    stored |= self.stored_names(variables).get(root, {None}) if NAMES_BY_STORES else {None}
                name = None
                if len(stored) == 1 and None not in stored:
                    name = self.emitter.local_name(next(iter(stored)))
                elif self.counts_loop(variables, items):
                    name = self.emitter.local_name(COUNTER_NAME)
                elif NAMES_BY_COMPARISONS and register not in result_registers:
                    # (not for a result: what a function hands back in a register it also works with is too
                    # many things for one comparison to name)
                    compared = set()
                    for root in roots:
                        compared |= self.compared_names(variables).get(root, set())
                    name = self.emitter.local_name(next(iter(compared))) if len(compared) == 1 else None
                if name is not None:
                    found[register] = name
                continue
            names = set()
            plumbing = True
            for item in items:
                if item[0] == "entry":
                    continue
                statement = statements.get(item[1])
                if not isinstance(statement, (ir.Call, ir.TailCall)) or statement.target is None and (
                        isinstance(statement, ir.TailCall) or statement.slot is not None):
                    plumbing = False    # (its own code sets it, or a call through memory leaves it)
                    break
                names |= self.names_at(statement, register)
            if not plumbing:
                continue
            for (statement_id, index), reaching in variables.implicit.items():
                if index != register or not reaching & definitions:
                    continue
                statement = statements.get(statement_id)
                if isinstance(statement, ir.Return):
                    continue    # (the function's own result: the name being worked out)
                if isinstance(statement, (ir.Call, ir.TailCall)) and statement.target is None and (
                        isinstance(statement, ir.TailCall) or statement.slot is not None):
                    plumbing = False
                elif isinstance(statement, ir.TailCall) or (isinstance(statement, ir.Call)
                                                            and self.really_reads(statement, index)):
                    names |= self.names_at(statement, register)
                elif not isinstance(statement, ir.Call):
                    plumbing = False
            if plumbing and len(names) == 1 and None not in names:
                name = self.emitter.local_name(names.pop())
                if name is not None:
                    found[register] = name
        return found

    def passed_names(self):
        """{(function called, register): the names of this function's variables it passes in the register} for
        PARAMS_BY_USE's names from the callers: a variable named for what it holds by its name, a constant by
        CONSTANT_PASSED, anything else (a variable still named after the register) by None."""
        variables = self.vars
        members = {}
        for item in list(variables.webs.parent):
            members.setdefault(variables.webs.find(item), []).append(item)
        statements = {}
        for block in self.function.blocks.values():
            for statement in block.statements + [block.end]:
                statements[id(statement)] = statement
        # (and the virtual registers past them: the 68000's CARRIED_PART_GLOBALS)
        plain = re.compile(r"(?:p_)?(?:" + "|".join(sorted({cpu.variable_name(index) for index
                                                            in set(range(64)) | set(cpu.current.registers)}, key=len,
                                                           reverse=True)) + r")(?:_\d+)?|ignored(?:\d+)?(?:_\d+)?")
        found = {}
        for (statement_id, register), reaching in variables.implicit.items():
            statement = statements.get(statement_id)
            if isinstance(statement, ir.TailCall) and statement.target is not None:
                targets = [statement.target & 0xFFFFFF]
            elif isinstance(statement, ir.Call) and statement.slot is None:
                targets = [statement.target & 0xFFFFFF] if statement.target is not None else list(statement.choices)
            else:
                continue
            names = set()
            for definition in reaching:
                root = variables.webs.find(definition)
                name = variables.names.get(root)
                constant = all(item[0] == "def" and isinstance(statements.get(item[1]), ir.SetReg)
                               and isinstance(statements[item[1]].value, ir.Const)
                               for item in members.get(root, [root]))
                names.add(CONSTANT_PASSED if constant else None if name is None or plain.fullmatch(name) else name)
            for target in targets:
                found.setdefault((self.emitter.resolve(target)[0], register), set()).update(names)
        return found

    def callees(self):
        """The functions this one calls or goes on in."""
        found = set()
        for block in self.function.blocks.values():
            for statement in block.statements + [block.end]:
                if isinstance(statement, ir.TailCall) and statement.target is not None:
                    found.add(self.emitter.resolve(statement.target & 0xFFFFFF)[0])
                elif isinstance(statement, ir.Call) and statement.slot is None:
                    targets = [statement.target & 0xFFFFFF] if statement.target is not None else list(statement.choices)
                    found |= {self.emitter.resolve(target)[0] for target in targets}
        return found

    def own_object(self):
        """{id(statement): registers that point at the object the function's code runs on, before it}: the
        object loop's (OWN_OBJECT_REGISTERS: R20 and R23 on the V60) when the function starts, and copies of
        them."""
        blocks = self.function.blocks
        own = set(OWN_OBJECT_REGISTERS)
        if pointers.HINTS_OVER_FAMILY:
            # (a parameter symbols.txt says points at another family's object is not the function's object)
            for index, kind in self.emitter.param_kinds.get(self.function.entry, {}).items():
                if pointers.family_of(kind) not in (None, self.family):
                    own.discard(index)
        start = {self.function.entry: frozenset(own)}
        pending = [self.function.entry]
        before = {}
        while pending:
            label = pending.pop()
            current = set(start[label])
            block = blocks[label]
            for statement in block.statements + [block.end]:
                before[id(statement)] = frozenset(current)
                if isinstance(statement, ir.SetReg):
                    value = statement.value
                    if isinstance(value, ir.Reg) and value.index in current:
                        current.add(statement.index)
                    elif OWN_THROUGH_STACK and isinstance(value, ir.Stack) and ("stack", value.offset) in current:
                        current.add(statement.index)    # (put back from where the function kept it)
                    else:
                        current.discard(statement.index)
                elif OWN_THROUGH_STACK and isinstance(statement, ir.SetStack):
                    # (the object kept on the function's stack while a call uses the register: PUSH IX ... POP IX)
                    if isinstance(statement.value, ir.Reg) and statement.value.index in current:
                        current.add(("stack", statement.offset))
                    else:
                        current.discard(("stack", statement.offset))
                elif isinstance(statement, (ir.Call, ir.Effect)):
                    before_call = set(current)
                    current -= {variable[1] for variable in self.emitter.flow.statement_writes(statement)
                                if variable[0] == "r"}
                    restored = self.emitter.restores_current(statement.target & 0xFFFFFF) \
                        if isinstance(statement, ir.Call) and statement.target is not None else (None, None)
                    # the object loop's cursor as it was on some way out, and the current object set from it
                    # (current_object = object_cursor at the end) or left as it was
                    if restored[1] == "kept" and 23 in before_call:
                        current.add(23)
                        if restored[0] == "cursor" or (restored[0] == "mixed" and 20 in before_call):
                            current.add(20)
            for successor in block.successors():
                merged = frozenset(current) if successor not in start else start[successor] & frozenset(current)
                if merged != start.get(successor):
                    start[successor] = merged
                    pending.append(successor)
        return before

    def field_lvalue(self, field, bits):
        return self.field_access(field, bits)[0]

    def field_access(self, field, bits):
        """(C, signed) for an access of 'bits' to a field: by the name of the family's own field when the
        function's object is accessed, or the structure's; a name that holds exactly those bytes first."""
        struct, offset, base, base_offset, _ = field[:5]
        index = field[5] if len(field) > 5 else None
        element_number = field[6] if len(field) > 6 else None    # (an element of a field that is an array)
        if pointers.REVERSED and pointers.ELEMENT_READS and struct in pointers.ELEMENTS:
            return self.element_read(struct, offset, base, base_offset, index, bits)
        family = self.field_family(field)
        layouts = self.emitter.layouts
        if base_offset and isinstance(base, ir.Op) and base.name == "add" and isinstance(base.args[0], ir.Const):
            # a constant place in the structure plus the rest: the structure's own address plus the rest
            base = ir.op("add", (ir.Const((base.args[0].value - base_offset) & 0xFFFFFFFF), base.args[1]), 32)
            base_offset = 0
        table = pointers.record_table_name(base.value & 0xFFFFFF) if isinstance(base, ir.Const) else None
        if table is not None:
            # a table of records by its name: hud_gauge_positions_3p[player].y
            pointer = table[0]
        elif index is not None and pointers.REVERSED and struct not in pointers.ELEMENTS:
            # records one after another run the other way in the host's memory (pointers.REVERSED): the one
            # 'index' records on is reached by moving the pointer, ANIMATION_FRAME(frame - 0xAu)->attack_box
            size = pointers.STRUCTS[struct]
            start = self.printer.any(base).text
            if isinstance(index, ir.Const):
                moved = pointers.signed((index.value & 0xFFFFFFFF) * size - base_offset)
                pointer = f"{struct.upper()}({start})" if not moved else \
                    f"{struct.upper()}({start} {'+' if moved > 0 else '-'} 0x{abs(moved):X}u)"
            else:
                number = self.record_number(index)
                if not re.fullmatch(r"[\w()]+", number):
                    number = f"({number})"
                moved = f" - 0x{base_offset:X}u" if base_offset else ""
                pointer = f"{struct.upper()}({start} + {number} * 0x{size:X}u{moved})"
            index = None
        else:
            start = self.printer.any(base).text
            pointer = f"{struct.upper()}({start})" if not base_offset else \
                f"{struct.upper()}({start} - 0x{base_offset:X}u)"
        if element_number is None and offset not in layouts.fields.get(struct, {}):
            for (array_struct, start), (element_bits, count) in pointers.FIELD_ARRAYS.items():
                width = element_bits // 8
                if array_struct == struct and count and start < offset < start + count * width:
                    # a constant place inside a field that is an array: its element (lcd_text[4], and
                    # AS32(lcd_text[4]) for the four characters written at once)
                    element_number = ir.Const((offset - start) // width, 32)
                    offset = start + (offset - start) % width
                    break
        element = struct in pointers.ELEMENTS
        if index is not None or element or table is not None:
            # a record (or an element) by its number: STRUCT(p)[i].field, NAME(p)[i]
            pointer = f"{pointer}[{self.record_number(index)}]"
            member = "" if element else "."
        else:
            member = "->"
        found = layouts.lookup(struct, offset)
        if found is None:
            # a place only the family's own fields name: a wider access the C writes as the fields it holds
            # (song_title_show's slide and y, one 32-bit write)
            scoped = layouts.scoped_field(struct, family, offset) if family is not None else None
            if scoped is None:
                raise EmitError(f"{self.function.name}: no field of {struct} at {offset:X}")
            view, scoped_name, scoped_offset, scoped_bits, scoped_signed = scoped
            text = f"{pointer}->{view}.{scoped_name}" + self.scoped_element(struct, family, scoped_offset, element_number)
            if scoped_offset == offset and scoped_bits == bits:
                return text, scoped_signed
            return cprint.part(bits, text, offset - scoped_offset, scoped_bits), False
        field_offset, field_bits = found
        name = pointer if element else f"{pointer}{member}{layouts.names[struct][field_offset]}"
        if element_number is not None:
            name = f"{name}[{self.record_number(element_number)}]"
        elif not element and layouts.array_count(struct, field_offset) is not None:
            name = f"{name}[0]"    # (the first element of a field that is an array, through its record)
        overlay = layouts.overlay(struct, offset, bits) if field_offset == offset else None
        if field_offset == offset and field_bits == bits:
            generic = name, layouts.signed[struct][offset], True
        elif overlay is not None and field_bits != bits:
            generic = f"{pointer}{member}{overlay[0]}", overlay[1], True
        else:
            generic = cprint.part(bits, name, offset - field_offset, field_bits), False, False
        if family is not None:
            scoped = layouts.scoped_field(struct, family, offset)
            if scoped is not None:
                view, scoped_name, scoped_offset, scoped_bits, scoped_signed = scoped
                text = f"{pointer}{member}{view}.{scoped_name}" + \
                    self.scoped_element(struct, family, scoped_offset, element_number)
                if scoped_offset == offset and scoped_bits == bits:
                    if field_offset == offset and field_bits == bits and layouts.names[struct][offset] == scoped_name \
                            and layouts.signed[struct][offset] == scoped_signed:
                        return generic[:2]    # the structure's own field, which the family only says more about
                    return text, scoped_signed
                overlay = layouts.scoped_overlay(struct, family, offset, bits) if scoped_offset == offset else None
                if overlay is not None:
                    return f"{pointer}{member}{view}.{overlay[0]}", overlay[1]
                # bytes of the family's field: a part of it, whatever the structure calls them; an access
                # that reaches past it is the structure's if the structure has a name for all of it (one of
                # its own, not one made of the offset: then the family's field names its start)
                if generic[2] and (offset - scoped_offset) * 8 + bits > scoped_bits \
                        and not generic[0].split("->")[-1].startswith("unk_"):
                    return generic[:2]
                return cprint.part(bits, text, offset - scoped_offset, scoped_bits), False
        self.note_missing(struct, offset, bits, base, base_offset, generic)
        return generic[:2]

    def element_read(self, struct, offset, base, base_offset, index, bits):
        """(C, signed) for a read of a value a pointer walks (ELEMENTS) where the structures run backwards
        (pointers.ELEMENT_READS): the value at its address, NAME(p + n), or one of another width there, NAME_16(p)"""
        element_bits, signed = memory.SIGNED[pointers.ELEMENTS[struct]]
        width = element_bits // 8
        start = self.printer.any(base).text
        moved = offset - base_offset
        if isinstance(index, ir.Const):
            moved += pointers.signed(index.value & 0xFFFFFFFF) * width
            index = None
        address = start
        if index is not None:
            number = self.record_number(index)
            if not re.fullmatch(r"[\w()]+", number):
                number = f"({number})"
            address += f" + {number}" if width == 1 else f" + {number} * 0x{width:X}u"
        if moved:
            address += f" {'+' if moved > 0 else '-'} 0x{abs(moved):X}u"
        if bits == element_bits:
            return f"{struct.upper()}({address})", signed
        return f"{struct.upper()}_{bits}({address})", False

    def rerolled_statements(self, statements, texts):
        """The C of a block's statements ('texts': each one's lines), with every run of one group of
        statements the code has REPEAT_MINIMUM times or more in a row (the same IR: a copy or a clear
        unrolled) as a counted loop. The groups' C may differ only in the names of the variables each one sets
        before it reads them (an instruction's own values, which the C names group by group); the loop's
        body is the last group's, so that what the run leaves for the code after it is in the names that
        code reads."""
        plain = (ir.SetReg, ir.SetTemp, ir.SetFlag, ir.Store)
        lines = []
        position = 0
        while position < len(statements):
            best = None
            for size in range(1, 17):
                group = statements[position:position + size]
                if len(group) < size or not all(isinstance(statement, plain) for statement in group):
                    break
                key = group_key(group)
                count = 1
                while position + (count + 1) * size <= len(statements) \
                        and group_key(statements[position + count * size:position + (count + 1) * size]) == key:
                    count += 1
                if count >= REPEAT_MINIMUM and (best is None or count * size > best[0] * best[1]) \
                        and same_group_text(texts, position, size, count):
                    best = (count, size)
            if best is None:
                lines += texts[position]
                position += 1
                continue
            count, size = best
            last = position + (count - 1) * size
            counter = "repeat"
            while counter in self.vars.declarations() or counter in self.temps:
                counter += "_"
            lines += [f"for (uint32_t {counter} = 0; {counter} < {count}u; {counter}++)", "{"]
            lines += ["\t" + line for index in range(last, last + size) for line in texts[index]]
            lines.append("}")
            position += count * size
        return lines

    def scoped_element(self, struct, family, offset, element_number):
        """'[i]' for an element of a family's field that is an array (at 'offset': the element's own place,
        or the array's start with the element's number), '' for any other field."""
        for (array_struct, array_family, start), (bits, count) in pointers.SCOPED_ARRAYS.items():
            width = bits // 8
            if array_struct == struct and array_family == family and start <= offset < start + width * count:
                if element_number is not None and offset == start:
                    return f"[{self.record_number(element_number)}]"
                return f"[{(offset - start) // width}]"
        return ""

    def array_width(self, struct, family, start):
        """The bytes of an element of the field that is an array at 'start' (the structure's or the family's),
        or None."""
        found = pointers.FIELD_ARRAYS.get((struct, start)) or pointers.SCOPED_ARRAYS.get((struct, family, start))
        return found[0] // 8 if found is not None else None

    def record_number(self, index):
        """C for the number of a record from a pointer (pointers.indexed_access): 0, 1, -1 for the one the
        pointer is in, the next, the one before; an expression, signed when a record before is added to it
        (so that a sum below 0 is a record before, as the pointer's arithmetic makes it)."""
        if index is None:
            return "0"
        if isinstance(index, ir.Const):
            value = index.value & 0xFFFFFFFF
            return str(value) if value < 0x80000000 else f"-{0x100000000 - value}"
        if pointers.SIGNED_RECORD_INDEXES:
            # (the CPU's signed byte index of a table of records, (int8_t)(x << 1) / 2, and a record after or before
            # it: the signed byte is an int already)
            def signed(node):
                if isinstance(node, ir.Op) and node.name == "sdiv" and isinstance(node.args[0], ir.Op) \
                        and node.args[0].name == "sext":
                    inner = self.printer.any(node.args[0])
                    return f"{cprint.Printer.wrap(inner, cprint.MULTIPLY)} / {node.args[1].value}"
                return None
            found = signed(index)
            if found is not None:
                return found
            if isinstance(index, ir.Op) and index.name == "add" and isinstance(index.args[1], ir.Const):
                found = signed(index.args[0])
                if found is not None:
                    step = index.args[1].value & 0xFFFFFFFF
                    return f"{found} + {step}" if step < 0x80000000 else f"{found} - {0x100000000 - step}"
        if isinstance(index, ir.Op) and index.name == "add" and isinstance(index.args[1], ir.Const) \
                and index.args[1].value & 0xFFFFFFFF >= 0x80000000:
            before = 0x100000000 - (index.args[1].value & 0xFFFFFFFF)
            return f"(int32_t)({self.printer.any(index.args[0]).text} - {before}u)"
        value = self.printer.any(index)
        small = pointers.offset_sized(index) and not any(isinstance(node, ir.Op) and node.name in ("sub", "neg")
                                                         for node in ir.walk(index))
        if value.ctype == "u32" and not value.signed and not small:
            # (a 32-bit number the code may have wrapped below 0: the processor's addresses wrap at 32 bits, a
            # C index past 0x7FFFFFFF does not, so it goes in as the signed number it stands for)
            return f"(int32_t){cprint.Printer.wrap(value, cprint.UNARY)}"
        return value.text

    def note_missing(self, struct, offset, bits, base, base_offset, generic):
        """Notes an access to the object types' own variables (from where the families' views start) that
        no family names: through the function's own object, under its family (or the function's name
        when it has none) (decompile.py --fields)."""
        region = self.emitter.layouts.region(struct)
        if struct != FAMILY_STRUCT or base_offset or region is None or offset < region or not isinstance(base, ir.Reg):
            return
        if not generic[0].split("->")[-1].startswith(("var_", "unk_")) and generic[2]:
            return    # a generic field with a name and the access's width
        where = self.statement_reading(base)
        if base.index not in self.own.get(where, frozenset()):
            return
        key = (self.family or f"function {self.function.name}", offset, bits)
        self.emitter.missing_fields.setdefault(key, set()).add(self.function.name)

    def fresh(self, stem):
        """A variable of the function's own for a value the C works out once: 'stem', or stem_2... when the
        function has a variable by that name already."""
        taken = set(self.temps.values()) | set(self.vars.declarations())
        name, number = stem, 1
        while name in taken:
            number += 1
            name = f"{stem}_{number}"
        self.temps[name] = name
        self.temp_bits[name] = 32
        return name

    def goto(self, label):
        self.referenced.add(label)
        return f"goto {self.emitter.label_text(label)};"

    def control_name(self, label):
        """The name of the control variable for the jumps to 'label' (gotos.py): the label's name without the
        words it starts with that the function's name has ("flood_fill_scan_row_found" in flood_fill_scan_row
        is found, "flood_fill_skip_parent_left_pairs" in flood_fill_scan_row_skip_parent left_pairs)."""
        words = self.emitter.label_text(label).split("_")
        own = set(self.function.name.split("_"))
        while len(words) > 1 and words[0] in own and words[1][:1].isalpha():
            words.pop(0)
        return "_".join(words)

    def control(self, name):
        """A control variable in the body being written: a mark that name_controls() replaces once the body
        shows every other name the function uses."""
        self.controls.setdefault(name, None)
        return CONTROL_MARK + name + CONTROL_MARK

    def forward_results(self, body):
        """'body' with the results the function only hands on: a register it takes and hands back by pointer
        whose variable the function itself never reads or sets, only passes to calls by pointer and copies back
        as they left it ("update(&count); ... *p_count = count; return;"), goes straight through: the caller's
        pointer is passed on (update(p_count)), with no copy of its own and nothing to copy back at each
        return. A result the ways out copy back from the variables of the register's values (and that comes in
        in its own), joined into one, that the function uses no more than twice for each copy back, is that
        variable: the function works on it through its pointer ("*p_count += 2u;"), with no copy in or back.
        A way out the register reaches unchanged copies nothing back either way. Neither is
        done for a result some call hands the same variable as another one (results nobody reads all go to
        the caller's 'ignored'): writing one through its pointer would change the other. The names of those
        variables go into self.forwarded (declarations leaves them out)."""
        self.forwarded = set()
        shared = self.emitter.shared_results.get(self.emitter.names.get(self.entry, self.function.name), set())
        if FLAG_FORWARD:
            body = self.forward_flags(body, shared)
        for value in self.results:
            if value[0] != "r":
                continue
            param = self.emitter.param_name(self.entry, value)
            if f"p_{param}" in shared:
                continue
            entry = self.vars.entry_name(value[1]) if self.vars.entry_live(value[1]) else None
            if entry is not None:
                # copying back the value as it came in, where nothing else reads or sets it, does nothing
                same = rf"\t+\*p_{param} = {entry};"
                rest = [line for line in body if not re.fullmatch(same, line)]
                if len(rest) < len(body) and not any(re.search(rf"(?<![\w.>]){entry}\b", line) for line in rest):
                    body = rest
                    self.forwarded.add(entry)
                    continue
            copies = [line for line in body if re.fullmatch(rf"\t+\*p_{param} = [^;]*;", line)]
            sources = [re.fullmatch(rf"\t+\*p_{param} = (\w+);", line) for line in copies]
            if not copies or None in sources:
                if COPY_BACK_DIRECT and copies:
                    body = self.forward_part(body, value, param, entry)
                continue    # (none, or a part of the register)
            sources = [found.group(1) for found in sources]
            # the variables of the values of the register the ways out hand back, and the one it comes in in,
            # are one variable (they never hold a value at the same time)
            names = sorted(set(sources) | ({entry} if entry is not None else set()), key=sources.count, reverse=True)
            name = entry if entry is not None else names[0]
            bits = register_bits(value[1]) if COPY_BACK_DIRECT else 32    # (the width of the caller's variable)
            if any(self.widths.get(each, 32) != bits or each in self.params for each in names):
                continue
            rest = [line for line in body if line not in copies]
            for other in names:
                if other != name:
                    rest = [re.sub(rf"(?<![\w.>]){other}\b", name, line) for line in rest]
            uses = sum(len(re.findall(rf"(?<![\w.>]){name}\b", line)) for line in rest)
            if uses == 0:
                continue
            pointed = sum(len(re.findall(rf"&{name}\b", line)) for line in rest)
            if uses == pointed:
                body = [re.sub(rf"&{name}\b", f"p_{param}", line) for line in rest]
            elif value not in self.not_copied and (COPY_BACK_DIRECT or uses - pointed <= 2 * len(copies)):
                # (a variable the function works on much more than it copies back keeps its own copy, unless
                # COPY_BACK_DIRECT: the copies back at every way out cost more than the pointer's uses)
                body = [through_pointer(line, name, param) for line in rest]
            else:
                continue
            self.forwarded.update(names)
        # (then what is still copied back from a call's result as the function ends: handed_on)
        for value in self.results:
            param = self.emitter.param_name(self.entry, value) if value[0] == "r" else None
            if param is not None and f"p_{param}" not in shared:
                body = self.handed_on(body, param)
        return body

    def forward_part(self, body, value, param, entry):
        """'body' with a part of a register that the function only passes on to calls by pointer, and copies back at
        its ways out ("*p_x = (*p_x & 0xFFFFFF00u) | (x & 0xFFu);", COPY_BACK_DIRECT), as the callers' pointer given to
        those calls. The function never reads or sets the variable itself, only the calls write it, and each writes
        a part the function may write (the summaries count what its callees may): where the variable starts as the
        caller's, what the copies back would put in the caller's is what the calls left there already; where it starts
        at zero, the same if the function writes the whole mask on every way out (the summaries' 'always'), and
        otherwise the copy back would clear what the caller's had. Otherwise 'body' as it is."""
        shared = self.emitter.shared_results.get(self.emitter.names.get(self.entry, self.function.name), set())
        if value in self.not_copied or f"p_{param}" in shared:
            return body
        part = re.compile(rf"\t+\*p_{param} = \(\*p_{param} & 0x([0-9A-F]+)u\) \| (?:(\w+)|\((\w+) & 0x[0-9A-F]+u\));")
        copies = [line for line in body if re.fullmatch(rf"\t+\*p_{param} = [^;]*;", line)]
        found = [part.fullmatch(line) for line in copies]
        if not copies or None in found:
            return body
        names = {each.group(2) or each.group(3) for each in found}
        masks = {each.group(1) for each in found}
        if len(names) != 1 or len(masks) != 1 or (entry is not None and names != {entry}):
            return body
        name = names.pop()
        mask = ~int(masks.pop(), 16) & 0xFFFFFFFF
        if entry is None and not self.emitter.always_covers(self.entry, value[1], mask):
            return body
        rest = [line for line in body if line not in copies]
        word = re.compile(rf"(?<![\w.>]){name}\b")
        uses = sum(len(word.findall(line)) for line in rest)
        pointed = sum(len(re.findall(rf"&{name}\b", line)) for line in rest)
        if uses == 0 or uses != pointed or self.widths.get(name, 32) != register_bits(value[1]) or name in self.params:
            return body
        self.forwarded.add(name)
        return [re.sub(rf"&{name}\b", f"p_{param}", line) for line in rest]

    def forward_flags(self, body, shared):
        """'body' with the flags the function only passes on (FLAG_FORWARD): a flag it takes in and hands back whose
        variable it never reads or sets, only gives to calls by pointer and copies back as the calls left it, goes
        straight through (the caller's pointer is passed on), and one it only hands back what a call returned
        ("carry = update(); *p_carry = carry;" ends in "*p_carry = update();") is that call's result written where
        it goes. Neither where the function reads the flag, or sets it any other way: its variable stays. The
        names of the variables go into self.forwarded."""
        for value in self.results:
            if value[0] != "f" or value in self.not_copied:
                continue
            param = self.emitter.param_name(self.entry, value)
            if f"p_{param}" in shared:
                continue
            name = value_name(value)
            word = re.compile(rf"(?<![\w.>]){re.escape(name)}\b")
            copy = re.compile(rf"(\t+)\*p_{re.escape(param)} = {re.escape(name)};")
            copies = [index for index, line in enumerate(body) if copy.fullmatch(line)]
            if not copies:
                continue
            rest = [line for line in body if not copy.fullmatch(line)]
            uses = sum(len(word.findall(line)) for line in rest)
            pointed = sum(len(re.findall(rf"&{re.escape(name)}\b", line)) for line in rest)
            if uses == pointed:
                body = [re.sub(rf"&{re.escape(name)}\b", f"p_{param}", line) for line in rest]
                self.forwarded.add(name)
                continue
            # (or each copy back follows the call that set the variable, with at most the copies of other results
            # between them: what the call returned is what goes back)
            sets = {}
            for index in copies:
                indent = copy.fullmatch(body[index]).group(1)
                before = index - 1
                while before >= 0 and re.fullmatch(rf"{indent}\*p_\w+ = \w+;", body[before]):
                    before -= 1
                assigned = re.fullmatch(rf"{indent}{re.escape(name)} = (\w+\(.*\));", body[before]) \
                    if before >= 0 else None
                if assigned is None or word.search(assigned.group(1)):
                    sets = None
                    break
                sets[before] = indent + f"*p_{param} = {assigned.group(1)};"
            if sets is None or uses != len(sets):
                if COPY_BACK_DIRECT:
                    # (the function reads or sets the flag itself: through the caller's pointer, as the registers')
                    body = [through_pointer(line, name, param) for line in rest]
                    self.forwarded.add(name)
                continue
            body = [sets.get(index, line) for index, line in enumerate(body) if index not in copies]
            self.forwarded.add(name)
        return body

    @staticmethod
    def handed_on(body, param):
        """'body' with a call whose result is the function's own as the function ends ("callee(&x); *p_x = x;
        return;", the original's jump on into the callee): the caller's pointer goes to the call, with the
        value the callee may take written there first ("*p_x = x; callee(p_x); return;"). The same either
        way: the callee leaves in it what it would have left in the variable, or the variable's value."""
        found = list(body)
        for index in range(1, len(found)):
            back = re.fullmatch(rf"(\t+)\*p_{param} = (\w+);", found[index])
            if back is None:
                continue
            indent, name = back.groups()
            # (the call, then the results copied back, then the end)
            first = index
            while first > 0 and re.fullmatch(rf"{indent}\*p_\w+ = \w+;", found[first - 1]):
                first -= 1
            last = index
            while last + 1 < len(found) and re.fullmatch(rf"{indent}\*p_\w+ = \w+;", found[last + 1]):
                last += 1
            call = found[first - 1] if first > 0 else ""
            ends = last + 1 == len(found) or found[last + 1] == f"{indent}return;"
            if not ends or not call.startswith(indent) or call[len(indent)] == "\t" or not call.endswith(");") \
                    or len(re.findall(rf"&{name}\b", call)) != 1 or f"p_{param}" in call:
                continue
            own = UNSET_NOT_COPIED and all(re.search(rf"(?<!&)\b{name}\b", line) is None or re.fullmatch(
                rf"\t+\*p_{param} = {name};", line) for line in body)
            found[first - 1:index + 1] = ([] if own else [found[index]]) \
                + [re.sub(rf"&{name}\b", f"p_{param}", call)] + found[first:index]
            if own:
                return FunctionWriter.handed_on(found, param)    # (a line less: the rest again)
        return found

    def name_controls(self, body):
        """'body' with the control variables named: each its own name, apart from every other name the
        function and the program use."""
        if not self.controls:
            return body
        text = "\n".join([self.prototype()] + body)
        taken = set(re.findall(r"[A-Za-z_]\w*", re.sub(CONTROL_PATTERN, " ", text)))
        for name in sorted(self.controls):
            chosen = CONTROL_NAMES.get(name, name)
            found, number = chosen, 2
            while found in taken or self.emitter.local_name(found) is None:
                found, number = f"{chosen}_{number}", number + 1
            self.controls[name] = found
            taken.add(found)
        return [re.sub(CONTROL_PATTERN, lambda match: self.controls[match.group(1)], line) for line in body]

    # ---- statements ----

    def expr(self, node):
        """C for a value that only needs to be right in its low bits (an assignment narrows it)."""
        return self.printer.any(node).text

    def exact(self, node):
        """C for a value that has to be exactly the IR value (an argument, a condition)."""
        return self.printer.exact(node).text

    def live_flags(self, statement):
        live = self.after.get(id(statement), set())
        return [flag for flag in cpu.current.flags if ("f", flag) in live]

    def flags_from(self, value, flags):
        shifts = {"z": 0, "s": 1, "ov": 2, "cy": 3}
        lines = []
        for flag in flags:
            shift = shifts[flag]
            source = value if shift == 0 else f"({value} >> {shift})"
            lines.append(f"{self.use(('f', flag))} = {source} & 1u;")
        return lines

    def statement(self, statement):
        self.current = statement
        if isinstance(statement, ir.SetTemp):
            # a temporary narrower than what it takes says the cut, as a store does (stored)
            value = self.exact(statement.value) if statement.temp.bits == 1 else \
                self.stored(statement.value, statement.temp.bits)
            return [f"{self.temp_name(statement.temp)} = {value};"]
        if isinstance(statement, ir.SetReg):
            if statement.index not in cpu.current.registers:
                raise EmitError(f"{self.function.name}: writes register {statement.index}")
            name = self.register_set(statement.index)
            changed = self.changed_in_place(statement, name)
            if changed is not None:
                return [changed]
            return [f"{name} = {self.narrowed(statement.value, self.widths.get(name, 32))};"]
        if isinstance(statement, ir.SetFlag):
            return [f"{self.use(('f', statement.name))} = {self.exact(statement.value)};"]
        if isinstance(statement, ir.SetStack):
            if statement.offset >= 0:
                raise EmitError(f"{self.function.name}: writes its caller's stack at {statement.offset:+d}")
            name = self.slot_name(ir.Stack(statement.offset, statement.bits))
            return [f"{name} = {self.stored(statement.value, statement.bits)};"]
        if isinstance(statement, ir.Store) and isinstance(statement.value, ir.Op)                 and statement.value.name in ("f.bits32", "f.bits64"):
            # a float or a double written to memory (floats.py): rounded to a float for a float's bytes
            stored = statement.value.args[0]
            if statement.value.name == "f.bits32":
                stored = ir.op("f.round32", (stored,), 64)
            macro = "MEMF" if statement.value.name == "f.bits32" else "MEMD"
            return [f"{macro}({self.expr(statement.address)}) = {self.expr(stored)};"]
        if isinstance(statement, ir.Store):
            value = statement.value
            field = self.fields.get(id(statement))
            if field is not None and field[0] == "io":
                # (through a pointer into a device of the board: the bus, at the address the code works out)
                named = self.emitter.memory.device(field[2].value & 0xFFFFFF) if isinstance(field[2], ir.Const) else None
                return [f"io_write{statement.bits}({named or self.printer.any(field[2]).text}, "
                        f"{self.stored(value, statement.bits)});"]
            target = self.memory(statement.address, statement.bits, id(statement))
            address = memory.constant_address(statement.address)
            if target is not None and target[2] and (address is None or not memory.bus_only(address, statement.bits)):
                if target[0].startswith(("AS", "AT")) or self.family_splits(statement):
                    split = self.split_store(statement)
                    if split is not None:
                        return split
                assigned = self.assignment(target[0], statement, target[1])
                if assigned.startswith(("AS", "AT")):
                    # (no name covers what it writes: the fields it writes bytes of, each by its name)
                    composed = self.composed_store(statement)
                    if composed is not None:
                        return composed
                return [assigned]
            text = self.stored(value, statement.bits)
            device = self.emitter.memory.device(address) if address is not None else None
            if device is not None:
                return [f"io_write{statement.bits}({device}, {text});"]    # (a register of a device, by name)
            where = self.emitter.memory.register(address) if address is not None else None
            return [f"mem_write{statement.bits}({where or self.expr(statement.address)}, {text});"]
        if isinstance(statement, ir.Effect):
            return self.effect(statement)
        if isinstance(statement, ir.Call):
            return self.call(statement)
        raise EmitError(f"{self.function.name}: cannot write {statement!r}")

    def stored(self, value, bits):
        """C for a value written to memory of 'bits' bits: a variable or a halfword that is wider than the
        destination (but narrower than an int, which converts silently) says the cut with a cast."""
        value = self.by_parts(value, bits)
        inner = value
        while isinstance(inner, ir.Op) and inner.name in ("zext", "fits", "trunc"):
            inner = inner.args[0]
        if isinstance(inner, ir.Reg) and (inner.index not in self.emitter.context
                                          or inner.index in self.scratch_context):
            width = self.widths.get(self.register_read(inner)[0], 32)
        elif isinstance(inner, ir.Load):
            width = inner.bits
        else:
            width = 32
        if bits < width < 32:
            if cprint.CAST_BOUNDS or cprint.CAST_IMPLICIT:
                found = self.printer.any(value)
                below = self.printer.limit(found, value)
                if cprint.CAST_IMPLICIT or (below is not None and below <= bits):
                    return found.text    # (C cuts it as it goes in; or it has no bits to cut)
            return f"({cprint.UNSIGNED[bits]})" + self.printer.wrap(self.printer.any(value), cprint.UNARY)
        return self.expr(value)

    @staticmethod
    def by_parts(value, bits):
        """'value', which goes into 'bits' bits, as the parts it is made of (cprint.BIT_FIELDS)"""
        return (bit_fields.rewritten(value, bits) if cprint.BIT_FIELDS else None) or value

    def narrowed(self, value, bits):
        """C for a value assigned to a variable of 'bits' bits: the bits above are dead, so a constant
        drops them and a wider value says the cut with a cast."""
        value = self.by_parts(value, bits)
        if bits >= 32:
            return self.expr(value)
        if isinstance(value, ir.Const):
            if bits == cpu.current.address_bits and value.bits == bits:
                return self.expr(value)    # a variable as wide as an address may hold one: named if it is
            return cprint.literal(value.value & ir.MASKS[bits], bits)
        inner = value
        while isinstance(inner, ir.Op) and inner.name in ("zext", "fits", "trunc"):
            if inner.name == "trunc" and inner.bits <= bits:
                if cprint.CAST_IMPLICIT and inner.bits == bits:
                    return self.expr(inner)    # (the variable of that width cuts it as it goes in)
                return self.exact(inner)    # already cut to the variable's width or less
            inner = inner.args[0]
        if inner.bits <= bits:
            return self.expr(value)
        if cprint.CAST_BOUNDS or cprint.CAST_IMPLICIT:
            found = self.printer.any(value)
            below = self.printer.limit(found, value)
            if cprint.CAST_IMPLICIT or (below is not None and below <= bits):
                return found.text    # (C cuts it as it goes into the variable; or it has no bits to cut)
        return f"({cprint.UNSIGNED[bits]})" + self.printer.wrap(self.printer.any(value), cprint.UNARY)

    def switch_value(self, index, numbers):
        """C for the value a switch is on: the index, exact. A sign extension from w bits whose cases all lie below
        2 ** (w - 1) is the value it extends (a sign extension changes nothing there; a value with its sign bit set
        matches no case either way) (CAST_BOUNDS)."""
        if cprint.CAST_BOUNDS and isinstance(index, ir.Op) and index.name == "sext" and len(index.args) == 2                 and isinstance(index.args[1], ir.Const) and index.args[0].bits == index.args[1].value:
            width = index.args[1].value
            if all(isinstance(number, int) and 0 <= number < 1 << (width - 1) for number in numbers):
                return self.exact(index.args[0])
        return self.exact(index)

    def assignment(self, lvalue, statement, signed=False):
        """'lvalue = value;', or 'lvalue op= x;' when the value is the lvalue itself and something."""
        value = statement.value
        while isinstance(value, ir.Op) and value.name in ("trunc", "fits") and value.bits == statement.bits:
            value = value.args[0]
        if isinstance(value, ir.Op) and value.name in ("add", "sub", "and", "or", "xor") and value.bits == statement.bits:
            left, right = value.args

            def reads_target(node):
                return isinstance(node, ir.Load) and node.address == statement.address and node.bits == statement.bits
            if not reads_target(left) and value.name != "sub" and reads_target(right):
                left, right = right, left
            if reads_target(left):
                if lvalue.startswith(("AS", "AT")) and value.name in ("and", "or", "xor") and isinstance(right, ir.Const):
                    better = self.whole_bits(statement.address, statement.bits, id(statement), right.value,
                                             0xFF if value.name == "and" else 0)
                    if better is not None:
                        text, constant, bits = better
                        symbol = {"and": "&=", "or": "|=", "xor": "^="}[value.name]
                        return f"{text} {symbol} {cprint.literal(constant, bits)};"
                return self.compound(lvalue, value.name, right)
        constant = statement.value
        while isinstance(constant, ir.Op) and constant.name in ("trunc", "fits") and constant.bits == statement.bits:
            constant = constant.args[0]
        if signed and isinstance(constant, ir.Const) and statement.bits == 32 and self.rom_address_name(constant):
            return f"{lvalue} = {self.rom_address_name(constant)};"
        if signed and isinstance(constant, ir.Const):
            # a signed field or variable gets the number it holds: -4, not 0xFCu
            return f"{lvalue} = {cprint.signed_literal(constant.value & ((1 << statement.bits) - 1), statement.bits)};"
        return f"{lvalue} = {self.stored(statement.value, statement.bits)};"

    def all_zero(self, node):
        """'a | b' for a test that several named fields or variables read at once are all 0
        (AS16(floor_slope) == 0u is (floor_slope | floor_type) == 0u); None when it is not that."""
        while isinstance(node, ir.Op) and node.name in ("zext", "fits"):
            node = node.args[0]
        if not isinstance(node, ir.Load):
            return None
        found = self.memory(node.address, node.bits, id(node))
        if found is None or not found[0].startswith(("AS", "AT")):
            return None
        pieces = self.tiling(node.address, node.bits, id(node))
        if pieces is None or len(pieces) < 2:
            return None
        return " | ".join(text for _, _, text in pieces)

    def bit_test(self, node):
        """'x & mask' for a test of bits of a part of a named field or variable (AS8(flags) & 4u), on the
        whole field or variable that holds them (flags & 4u); None when it is not that."""
        if not isinstance(node, ir.Op) or node.name != "and":
            return None
        load, mask = node.args
        if isinstance(load, ir.Const):
            load, mask = mask, load
        while isinstance(load, ir.Op) and load.name in ("zext", "fits", "trunc"):
            load = load.args[0]
        if not isinstance(load, ir.Load) or not isinstance(mask, ir.Const):
            return None
        found = self.memory(load.address, load.bits, id(load))
        if found is None or not found[0].startswith(("AS", "AT")):
            return None
        better = self.whole_bits(load.address, load.bits, id(load), mask.value & ((1 << load.bits) - 1), 0)
        if better is None:
            return None
        text, constant, bits = better
        return f"{text} & {cprint.literal(constant, bits)}"

    def whole_bits(self, address, bits, key, constant, fill):
        """For an operation with 'constant' on the access of 'bits' at 'address': the named field or
        variable that holds every byte it changes or tests (a byte of the constant other than 'fill'),
        and the constant for it (its other bytes 'fill'): (C, constant, bits), or None."""
        size = bits // 8
        touched = [index for index in range(size) if (constant >> cpu.byte_shift(index, size)) & 0xFF != fill]
        if not touched:
            return None
        found = self.exact_holder(address, bits, key, touched[0], touched[-1] + 1)
        if found is None:
            return None
        text, before, width = found
        value = 0
        for index in range(width // 8):
            byte = index - before
            part = (constant >> cpu.byte_shift(byte, size)) & 0xFF if 0 <= byte < size else fill
            value |= part << cpu.byte_shift(index, width // 8)
        return text, value, width

    def exact_holder(self, address, bits, key, low, high):
        """The narrowest field or variable with a name of its own (no AS/AT) that holds bytes [low, high)
        of the access of 'bits' at 'address': (C, how many bytes it starts before the access, its bits),
        or None."""
        field = self.fields.get(key)
        if field is not None and field[0] in pointers.STRUCTS:
            struct, offset, base, base_offset, kind_family = field[:5]
            layouts = self.emitter.layouts
            family = self.field_family(field)
            candidates = set()
            for start in range(offset + low, offset + low - 4, -1):
                width = layouts.fields.get(struct, {}).get(start)
                if width is not None:
                    candidates.add((start, width))
                for (overlay_start, overlay_bits) in layouts.overlays.get(struct, {}):
                    if overlay_start == start:
                        candidates.add((start, overlay_bits))
                if family is not None:
                    scoped = layouts.scoped_field(struct, family, start)
                    if scoped is not None:
                        candidates.add((scoped[2], scoped[3]))
                    for (overlay_start, overlay_bits) in layouts.scoped_overlays.get(struct, {}).get(family, {}):
                        if overlay_start == start:
                            candidates.add((start, overlay_bits))
            for start, width in sorted(candidates, key=lambda candidate: candidate[1]):
                if start <= offset + low and offset + high <= start + width // 8:
                    text = self.field_lvalue((struct, start, base, base_offset, kind_family) + field[5:], width)
                    if not text.startswith(("AS", "AT")):
                        return text, offset - start, width
            return None
        value = memory.constant_address(address)
        if field is not None or value is None:
            return None
        named = self.emitter.memory
        candidates = []
        scoped = named.scoped.get(self.global_family) if self.global_family else {}
        for start in range(value + low, value + low - 4, -1):
            if start in scoped:
                candidates.append((scoped[start].bits, start, scoped[start].name))
                continue
            item = named.variables.get(memory.own_copy(start))
            if item is not None and not item.indexed:
                candidates.append((item.bits, start, item.name))
            for width in (8, 16, 32):
                overlay = named.overlays.get((start, width))
                if overlay is not None:
                    candidates.append((width, start, overlay.name))
        for width, start, name in sorted(candidates):
            if start <= value + low and value + high <= start + width // 8 and not memory.bus_only(start, width):
                return name, value - start, width
        return None

    def rom_address_name(self, node):
        """NAME_ADDRESS for a constant that is the address of a table, data or code of the program ROM with
        a name, where it can only be that: not a whole 16.16 number (0x80000 is 8.0) nor one below 0x10000,
        nor what the code masks, shifts or multiplies. A field that holds a number (z, speed_x) can hold
        such an address too ("z = ending_dust_cloud_frames_ADDRESS"), as can a base an offset is added to
        ("palette_list += sign_palette_lists_ADDRESS"). None otherwise."""
        if not isinstance(node, ir.Const) or node.bits != cpu.current.address_bits or id(node) in self.numbers():
            return None
        value = node.value
        if value < 0x10000 or not value & 0xFFFF or not memory.program_rom(value):
            return None
        named = self.emitter.address_text(value)
        return named[0] if named is not None else self.emitter.code_addresses.get(value)

    def compound(self, lvalue, operation, right):
        """'lvalue op= right;', or ++ and --; adding 0xFFFFFFFA takes 6 away, as the expressions say it."""
        named = self.rom_address_name(right) if operation in ("add", "sub") else None
        if named is not None:
            return f"{lvalue} {'+=' if operation == 'add' else '-='} {named};"
        if operation in ("add", "sub") and isinstance(right, ir.Const):
            number = self.printer.number_name(right)
            if number is not None:
                # a number of the function by its name (a screen's edge), as the expressions print it
                return f"{lvalue} {'+=' if operation == 'add' else '-='} {number};"
            bits = right.bits
            value = right.value & ((1 << bits) - 1)
            if value >> (bits - 1) and (1 << bits) - value < 0x10000:
                operation = "sub" if operation == "add" else "add"
                value = (1 << bits) - value
            if value == 1:
                return f"{lvalue}{'++' if operation == 'add' else '--'};"
            return f"{lvalue} {'+=' if operation == 'add' else '-='} {cprint.literal(value, bits)};"
        symbol = {"add": "+=", "sub": "-=", "and": "&=", "or": "|=", "xor": "^="}[operation]
        if operation == "and" and isinstance(right, ir.Const):
            cleared = cprint.inverted_mask(right.value, right.bits)
            if cleared is not None:
                return f"{lvalue} &= {cleared};"
        return f"{lvalue} {symbol} {self.expr(right)};"

    def numbers(self):
        """ids of the constants that are numbers whatever their value: what the code masks, shifts,
        multiplies, divides or adds with, and whole 16.16 values (0x80000 is 8.0 and the address of
        spawn_objects_by_handler) outside an object's handler, and but for a board memory's start the
        function puts in a variable it reads or writes memory through (ram_cursor = VIDEO_RAM)."""
        if hasattr(self, "_numbers"):
            return self._numbers
        found = set()
        summed = set()
        pointing = self.address_variables()
        numeric = {"and", "or", "xor", "mul", "mulu", "shl", "shr", "sar", "div", "divu", "rem",
                   "remu", "udiv", "urem", "sdiv", "srem"}
        for block in self.function.blocks.values():
            for statement in block.statements + [block.end]:
                for expression in ir.statement_expressions(statement):
                    for node in ir.walk(expression):
                        if isinstance(node, ir.Op) and (node.name in numeric or node.name.startswith("helper:")):
                            found |= {id(arg) for arg in node.args if isinstance(arg, ir.Const)}
                        elif isinstance(node, ir.Op) and node.name in ("add", "sub"):
                            summed |= {id(arg) for arg in node.args if isinstance(arg, ir.Const)}
                        elif isinstance(node, ir.Const) and not node.value & 0xFFFF:
                            hit = self.fields.get(id(statement))
                            if isinstance(statement, ir.Store) and statement.value is node \
                                    and hit is not None and hit[:2] == ("object", dataflow.handler_slot()):
                                continue
                            if isinstance(statement, ir.SetReg) and statement.value is node \
                                    and node.value in BOARD_MEMORIES \
                                    and self.vars.def_name(statement, statement.index) in pointing:
                                continue
                            found.add(id(node))
        if NUMBERS_BY_FIELD:
            found |= self.field_numbers()
        self._numbers = found
        self._summed = summed
        return found

    def field_numbers(self):
        """ids of the constants the function stores into a field symbols.txt types as a number, or compares with
        what one holds (NUMBERS_BY_FIELD): an object's or a layer's x and y are positions, whatever the program
        has at that address"""
        def bare(node):
            while isinstance(node, ir.Op) and node.name in ("zext", "sext", "trunc", "fits"):
                node = node.args[0]
            return node
        found = set()
        for block in self.function.blocks.values():
            for statement in block.statements + [block.end]:
                if isinstance(statement, ir.Store):
                    value = bare(statement.value)
                    if isinstance(value, ir.Const) and self.holds_number(statement, statement.bits, statement):
                        found.add(id(value))
                for expression in ir.statement_expressions(statement):
                    for node in ir.walk(expression):
                        if not (isinstance(node, ir.Op) and node.name in COMPARISONS and len(node.args) == 2):
                            continue
                        for constant, other in (node.args, node.args[::-1]):
                            other = bare(other)
                            if isinstance(constant, ir.Const) and isinstance(other, ir.Load) \
                                    and self.holds_number(other, other.bits, statement):
                                found.add(id(constant))
        return found

    def holds_number(self, node, bits, statement=None):
        """True for an access (a load, or a store's statement) of the whole of a field symbols.txt names and types
        as a number: no structure, region or code after its type, in its family's view or the structure's"""
        hit = self.fields.get(id(node))
        if hit is None or hit[0] not in pointers.STRUCTS:
            return False
        struct, offset = hit[0], hit[1]
        layouts = self.emitter.layouts
        family = self.field_family(hit, statement)
        scoped = layouts.scoped_field(struct, family, offset) if family is not None else None
        if scoped is not None:
            # (a pointer in the family's view, or in the view of a family it is a kind of, is no number)
            pointed = any(key[0] == struct and key[2] == offset and (family == key[1] or family.startswith(key[1] + "_"))
                          for key in pointers.SCOPED_TARGETS)
            return scoped[2] == offset and scoped[3] == bits and not scoped[1].startswith("unk_") and not pointed
        if layouts.lookup(struct, offset) != (offset, bits):
            return False
        name = layouts.names.get(struct, {}).get(offset, "unk_")
        return not name.startswith("unk_") and (struct, offset) not in pointers.TARGETS

    def address_variables(self):
        """The variables the function reads or writes memory through (in the address of a load or a store)."""
        found = set()
        for block in self.function.blocks.values():
            for statement in block.statements + [block.end]:
                addresses = [statement.address] if isinstance(statement, ir.Store) else []
                for expression in ir.statement_expressions(statement):
                    addresses += [node.address for node in ir.walk(expression) if isinstance(node, ir.Load)]
                for address in addresses:
                    for node in ir.walk(address):
                        if isinstance(node, ir.Reg) and (node.index not in self.emitter.context
                                                         or node.index in self.scratch_context):
                            found.add(self.vars.use_name(node))
        found.discard(None)
        return found

    def sum_operands(self):
        """ids of the constants added or taken away: a table's address plus an offset can be one, but code
        is not reached that way."""
        self.numbers()
        return self._summed

    def changed_in_place(self, statement, name):
        """'name op= x;' for an assignment of the variable's own value and something, or None."""
        value = statement.value
        while isinstance(value, ir.Op) and value.name in ("trunc", "fits", "zext"):
            value = value.args[0]
        if not isinstance(value, ir.Op) or value.name not in ("add", "sub", "and", "or", "xor"):
            return None
        width = self.widths.get(name, 32)
        if value.bits < width:
            return None    # the operation wraps at fewer bits than the variable holds

        def own(node):
            while isinstance(node, ir.Op) and node.name in ("zext", "fits", "trunc") and node.bits >= width:
                node = node.args[0]
            return isinstance(node, ir.Reg) and node.index == statement.index and node.bits >= width \
                and self.vars.use_name(node) == name
        left, right = value.args
        if not own(left) and value.name != "sub" and own(right):
            left, right = right, left
        if not own(left):
            return None
        return self.compound(name, value.name, right)

    def effect(self, statement):
        name = statement.name
        args = statement.args
        if name == "frame_wait":
            return [f"frame_wait({self.expr(args[0])});"]
        if name == "take_interrupts":
            return ["take_interrupts();"]
        if name == "frame_end":
            return ["frame_end();"]
        if name == "swap_tasks":
            return ["swap_tasks();"]
        if name == "halt":
            return ["halt();"]
        if name == "invalid_operand":
            return [f"invalid_operand(0x{args[0].value:06X}u);"]
        if name == "breakpoint":
            return ["breakpoint();"]
        if name == "invalid_jump":
            # (a return to what the function pushed: stack.py)
            return [f"{cpu.current.invalid_jump}({self.expr(args[0])});"]
        if name == "load_privileged":
            return [f"load_privileged({self.expr(args[0])}, {self.expr(args[1])});"]
        if name == "write_psw":
            value = self.fresh("psw")
            return [f"{value} = {self.expr(args[0])};", f"psw_write({value});"] \
                + self.flags_from(value, self.live_flags(statement))
        if name == "update_psw":
            mask = args[1]
            if isinstance(mask, ir.Const) and not mask.value & 0xF:
                # only control bits change: the flags stay as they are
                if mask.value == PSW_INTERRUPTS and isinstance(args[0], ir.Const):
                    return ["interrupts_on();" if args[0].value & PSW_INTERRUPTS else "interrupts_off();"]
                return [f"psw_update(psw, {self.expr(args[0])}, {self.expr(mask)});"]
            value = self.fresh("psw")
            flags = ", ".join(self.use(("f", flag)) for flag in cpu.current.flags)
            return [f"{value} = psw_update(psw_read({flags}), {self.expr(args[0])}, {self.expr(args[1])});"] \
                + self.flags_from(value, self.live_flags(statement))
        if name == "move_string":
            shorter = self.string_move(statement)
            if shorter is not None:
                return [shorter]
            source, length1, dest, length2, size, fill, downward = (self.exact(arg) for arg in args)
            # (R26, the fill, only where the move fills)
            fill_value = "0u" if isinstance(args[5], ir.Const) and not args[5].value else self.fill_register()
            return [f"move_string({source}, {length1}, {dest}, {length2}, {size}, {fill}, {downward}, "
                    f"{fill_value}, &{self.register_set(27)}, &{self.register_set(28)});"]
        if name in ("move_bits_down", "move_bits_up"):
            values = ", ".join(self.exact(arg) for arg in args)
            return [f"{name}({values}, &{self.register_set(27)}, &{self.register_set(28)});"]
        if name == "search_bytes":
            values = ", ".join(self.exact(arg) for arg in args)
            return [f"search_bytes({values}, &{self.register_set(27)}, &{self.register_set(28)});"]
        if name == "search_bits_up":
            values = ", ".join(self.exact(arg) for arg in args[:4])
            return [f"{self.register_set(args[4].value)} = {name}({values}, &{self.register_set(28)});"]
        if name in ("divx", "divux"):
            divisor, register, _ = args
            if not isinstance(register, ir.Const) or register.value >= 29:
                raise EmitError(f"{self.function.name}: {name} into memory")
            low = self.register_set(register.value)
            high = self.register_set(register.value + 1)
            lines = [f"{name}_pair({self.exact(divisor)}, &{low}, &{high});"]
            live = self.after.get(id(statement), set())
            if ("f", "s") in live:
                lines.append(f"{self.use(('f', 's'))} = {low} >> 31;")
            if ("f", "z") in live:
                lines.append(f"{self.use(('f', 'z'))} = (uint32_t)({low} == 0u);")
            return lines
        raise EmitError(f"{self.function.name}: effect {name}")

    def string_move(self, statement):
        """A MOVCU/MOVCD that copies or fills whole elements, when nothing reads the end addresses it leaves
        in R27 and R28, as one of support.h's move_* and set_* (or None)."""
        source, length1, dest, length2, size, fill, downward = statement.args
        if not all(isinstance(arg, ir.Const) for arg in (size, fill, downward)) or size.value not in (1, 2):
            return None
        if any(variable[0] == "r" and variable[1] in (27, 28) for variable in self.after.get(id(statement), set())):
            return None
        unit = "bytes" if size.value == 1 else "halfwords"
        if length1 == length2:
            # the same count both ways: a copy (MOVCD from the last element down, for overlapping moves)
            backward = "_backward" if downward.value else ""
            return f"move_{unit}{backward}({self.address_argument(dest)}, {self.address_argument(source)}, " \
                   f"{self.exact(length1)});"
        if fill.value and not downward.value and length1 == ir.Const(0, length1.bits):
            return f"set_{unit}({self.address_argument(dest)}, {self.exact(length2)}, {self.fill_register()});"
        return None

    def fill_register(self):
        """The variable a string move's fill (R26) is read from."""
        name = self.vars.implicit_name(self.current, 26) if 26 not in self.emitter.context else None
        return name if name is not None else self.use(("r", 26))

    def address_argument(self, node):
        """C for what a helper takes as an address: a constant one by its name, or as a place in the work
        RAM or one of the board's memories (WORK_RAM + 0x8000u), even with low bits all zero."""
        if isinstance(node, ir.Const):
            named = self.emitter.address_text(node.value)
            if named is not None:
                return named[0]
            if memory.work_ram(node.value & 0xFFFFFF) and node.value == node.value & 0xFFFFFF:
                offset = node.value - 0x200000
                return "WORK_RAM" if not offset else f"WORK_RAM + 0x{offset:X}u"
        return self.exact(node)

    def arguments(self, target, return_address, entry=None):
        values = []
        second = self.emitter.second_entries.get(target)
        if second:
            # which way into it: 0 its first instruction, then the others in order
            values.append("0u" if entry is None else f"{second.index(entry) + 1}u")
        if target in self.emitter.needs_return_address:
            if return_address is None:
                values.append("return_address")
            else:
                values.append(f"0x{return_address:06X}u")
        widths = self.emitter.param_widths.get(target, {})
        for value in self.emitter.by_value(target):
            if value[0] != "r":
                values.append(self.use(value))
                continue
            if self.never_set(value[1]):
                # nothing in this function sets the register, and it is no parameter of its own: 0
                values.append("0u")
                continue
            name = self.implicit_value(value[1])
            width = widths.get(value[1], 32)
            # a parameter narrower than the variable takes its low bits, and says so
            values.append(name if self.widths.get(name, 32) <= width or cprint.CAST_IMPLICIT
                          else f"({cprint.UNSIGNED[width]}){name}")    # (CAST_IMPLICIT: the callee's parameter cuts it)
        for value in self.emitter.by_pointer(target):
            values.append("&" + (self.register_set(value[1]) if value[0] == "r" else self.use(value)))
        return ", ".join(values)

    def never_set(self, index):
        """True if the call being written reads a register this function never sets and does not take:
        its variable still holds the 0 it starts with."""
        if index in self.emitter.context:
            return False
        reaching = self.vars.implicit.get((id(self.current), index))
        return reaching == frozenset([("entry", index)]) and index not in self.vars.entry_registers

    def call_expression(self, target, return_address, entry=None):
        target, entry = self.emitter.resolve(target, entry)
        if target not in self.emitter.names:
            raise EmitError(f"{self.function.name}: calls {target:06X}, which is no function")
        if FLAG_CALL_NAMES or FLAG_DUMMIES:
            self.note_flag_call(target)
        return f"{self.emitter.names[target]}({self.arguments(target, return_address, entry)})"

    def note_flag_call(self, target):
        """Notes, for each flag the call being written hands back, whether anything reads it after the call (a tail
        call hands it on when the function hands that flag back too)"""
        live = self.after.get(id(self.current)) if isinstance(self.current, ir.Call) else None
        for value in self.emitter.signatures[target].results:
            if value[0] != "f":
                continue
            if isinstance(self.current, ir.Call):
                alive = live is None or value in live
            else:
                alive = value in self.results or value == self.returned
            self.flag_calls.setdefault((target, value[1]), []).append(alive)

    def call_text(self, target, return_address, entry=None):
        """The call as a statement; the value it returns goes to its variable."""
        returned = self.emitter.returned(self.emitter.resolve(target, entry)[0])
        call = self.call_expression(target, return_address, entry)
        if returned is None:
            return f"{call};"
        if returned[0] == "r" and isinstance(self.current, ir.Call):
            live = self.after.get(id(self.current))
            if live is not None and not any(variable[0] == "r" and variable[1] == returned[1] for variable in live):
                return f"{call};"    # nothing reads what it returns
        if returned[0] == "r" and isinstance(self.current, ir.TailCall) \
                and returned[1] not in self.end_registers(ir.Return()):
            return f"{call};"    # a tail call whose value this function does not hand back
        if DEAD_FLAG_RESULTS and returned[0] == "f":
            if isinstance(self.current, ir.Call):
                live = self.after.get(id(self.current))
                if live is not None and not any(variable[0] == "f" and variable[1] == returned[1] for variable in live):
                    return f"{call};"    # nothing reads the flag it hands back
            elif isinstance(self.current, ir.TailCall) and returned not in self.results \
                    and returned != self.returned:
                return f"{call};"    # a tail call whose flag this function does not hand back
        target_name = self.register_set(returned[1]) if returned[0] == "r" else self.use(returned)
        return f"{target_name} = {call};"

    def call(self, statement):
        if statement.target is not None:
            return [self.call_text(statement.target & 0xFFFFFF, statement.return_address)]
        if statement.slot is not None:
            return [f"call_code({self.expr(statement.address)});"]
        if not statement.choices:
            raise EmitError(f"{self.function.name}: a computed call with no known targets")
        indexed = switch_index(statement.address, statement.choices, self.emitter.read32)
        if indexed is not None:
            # a call through a table: on the index the table is read with
            index, numbers = indexed
            lines = [f"switch ({self.switch_value(index, [n for found in numbers.values() for n in found])})", "{"]
            for choice in sorted(statement.choices, key=lambda choice: min(numbers[choice])):
                lines += [f"case {number}:" for number in sorted(numbers[choice])]
                lines += ["\t" + self.call_text(choice, statement.return_address), "\tbreak;"]
            lines += checked_default("", self.expr(statement.address)) + ["}"]
            return lines
        offsets = offset_switch(statement.address, statement.choices)
        if offsets is not None:
            # into a table of code: on the offset into it
            offset, positions = offsets
            lines = [f"switch ({self.exact(offset)})", "{"]
            for choice in sorted(statement.choices, key=lambda choice: positions[choice]):
                lines += [f"case 0x{positions[choice]:X}u:", "\t" + self.call_text(choice, statement.return_address),
                          "\tbreak;"]
            lines += checked_default("", self.expr(statement.address)) + ["}"]
            return lines
        target = self.expr(statement.address)
        lines = [f"switch ({target})", "{"]
        if not re.fullmatch(r"\w+", target) and (CHECKED_JUMPS or not PLAIN_SWITCHES):
            # (the address once, for the cases and the default)
            value = target
            target = self.fresh("jump_target")
            lines = [f"{target} = {value};", f"switch ({target})", "{"]
        for choice in statement.choices:
            lines += [f"case {self.emitter.code_case(choice)}:", "\t" + self.call_text(choice, statement.return_address),
                      "\tbreak;"]
        lines += checked_default("", target) + ["}"]
        return lines

    def ending(self, end):
        """Lines for a block end that leaves the function."""
        self.current = end
        if isinstance(end, ir.Return):
            return self.copy_out() + [self.return_text()]
        if isinstance(end, ir.TailCall):
            if self.returned is not None and self.emitter.returned(self.emitter.resolve(end.target, end.entry)[0]) \
                    == self.returned:
                self.not_copied.update(self.results)
                return [f"return {self.call_expression(end.target, None, end.entry)};"]
            return [self.call_text(end.target, None, end.entry)] + self.copy_out() + [self.return_text()]
        if isinstance(end, ir.InterruptReturn):
            if not (isinstance(end.frame, ir.Const) and end.frame.value == 0):
                raise EmitError(f"{self.function.name}: RETIS drops stack")
            if self.has_results:
                raise EmitError(f"{self.function.name}: an interrupt handler with results")
            return ["return;"]
        raise EmitError(f"{self.function.name}: block end {end!r}")

    def copy_out(self):
        """Back through the result pointers: of a register, only the parts the function may write; the
        caller's other bits stay as they were."""
        lines = []
        for value in self.results:
            name, text = self.emitter.param_name(self.entry, value), self.out_value(value)
            if value[0] == "r" and isinstance(self.current, ir.Return) and self.vars.unchanged(self.current, value[1]):
                # (nothing on the way here wrote the register: through its pointer nothing would be written either)
                continue    # as it came in: the caller's variable already holds it (after a tail call it may not)
            if value[0] == "r":
                mask = self.emitter.written_mask(self.entry, value[1])
                if not mask:
                    self.not_copied.add(value)
                    continue    # it never writes it (a result only for the others it shares a signature with)
                if mask != 0xFFFFFFFF:
                    width = self.widths.get(text, 32)
                    part = text if width <= mask.bit_length() else f"({text} & 0x{mask:X}u)"
                    lines.append(f"*p_{name} = (*p_{name} & 0x{~mask & 0xFFFFFFFF:X}u) | {part};")
                    continue
            lines.append(f"*p_{name} = {text};")
        return lines

    def out_value(self, value):
        return self.register_value(value[1]) if value[0] == "r" else self.use(value)

    def return_text(self):
        return f"return {self.out_value(self.returned)};" if self.returned is not None else "return;"

    # ---- the tree of structure.py ----

    def nodes(self, nodes, depth):
        lines = []
        for position, node in enumerate(nodes):
            lines += self.node(node, depth, position == len(nodes) - 1)
        return lines

    def node(self, node, depth, last):
        pad = "\t" * depth
        if isinstance(node, structure.Label):
            if node.label not in self.labels:
                return []
            return ["\t" * (depth - 1) + f"{self.emitter.label_text(node.label)}:" + (";" if last else "")]
        if isinstance(node, structure.Code):
            lines = []
            if self.emitter.trace and isinstance(node.label, int):
                lines.append(f"game_trace_block(0x{node.label:06X}u);")
            texts = []
            for statement in node.statements:
                # an assignment of a variable to itself (two registers that hold one variable) does nothing
                texts.append([line for line in self.statement(statement) if not SELF_ASSIGNMENT.fullmatch(line)])
            if self.emitter.reroll_statements:
                lines += self.rerolled_statements(node.statements, texts)
            else:
                lines += [line for text in texts for line in text]
            if self.emitter.reroll:
                lines = rerolled(lines)
            return [pad + line for line in lines]
        if isinstance(node, structure.End):
            return [pad + line for line in self.ending(node.end)]
        if isinstance(node, structure.Break):
            return [pad + "break;"]
        if isinstance(node, structure.Continue):
            return [pad + "continue;"]
        if isinstance(node, structure.Goto):
            return [pad + f"goto {self.emitter.label_text(node.label)};"]
        if isinstance(node, structure.Mark):
            value = node.value
            text = ("true" if value.value else "false") if isinstance(value, ir.Const) else self.exact(value)
            return [pad + f"{self.control(node.name)} = {text};"]
        if isinstance(node, structure.If):
            return self.if_lines(node, depth)
        if isinstance(node, structure.Loop):
            body = self.braced(node.body, depth)
            if node.kind == "while":
                return [pad + f"while ({self.exact(node.condition)})"] + body
            if node.kind == "do":
                body[-1] = pad + f"}} while ({self.exact(node.condition)});"
                return [pad + "do"] + body
            return [pad + "for (;;)"] + body
        if isinstance(node, structure.Switch) and isinstance(node.value, ir.EntryPoint):
            # the way the function was entered by (its callers pass it)
            lines = [pad + "switch (entry_point)", pad + "{"]
            for values, body in node.cases:
                lines += [pad + f"case {value}:" for value in values]
                lines += self.nodes(body, depth + 1)
            return lines + [pad + "}"]
        if isinstance(node, structure.Switch):
            indexed = switch_index(node.value, [value for values, _ in node.cases for value in values],
                                   self.emitter.read32)
            if indexed is not None:
                index, numbers = indexed
                lines = [pad + f"switch ({self.switch_value(index, [n for found in numbers.values() for n in found])})",
                         pad + "{"]
                for values, body in node.cases:
                    for number in sorted(n for value in values for n in numbers[value]):
                        lines.append(pad + f"case {number}:")
                    lines += self.nodes(body, depth + 1)
                # an index whose own bits keep it inside the table (quadrant >> 14 of a halfword, 0-3, for
                # four entries) takes no way past it
                covered = {n for found in numbers.values() for n in found}
                largest = largest_value(index)
                if largest is None or largest >= len(covered) or not all(n in covered for n in range(largest + 1)):
                    lines += checked_default(pad, self.expr(node.value))
                return lines + [pad + "}"]
            offsets = offset_switch(node.value, [value for values, _ in node.cases for value in values])
            if offsets is not None:
                offset, positions = offsets
                lines = [pad + f"switch ({self.exact(offset)})", pad + "{"]
                for values, body in node.cases:
                    lines += [pad + f"case 0x{positions[value]:X}u:" for value in values]
                    lines += self.nodes(body, depth + 1)
                lines += checked_default(pad, self.expr(node.value)) + [pad + "}"]
                return lines
            keys = [value for values, _ in node.cases for value in values]
            if keys and max(keys) < memory.ROM_NAMES_FROM:
                # (its cases are below any code: numbers, what a jump into slots adds to where they are)
                lines = [pad + f"switch ({self.exact(node.value)})", pad + "{"]
                largest = largest_value(node.value)
                for values, body in node.cases:
                    # (not a case the index cannot be: its own bits keep it below)
                    reached = [value for value in sorted(values) if largest is None or value <= largest]
                    if not reached:
                        continue
                    lines += [pad + f"case 0x{value:X}u:" for value in reached]
                    lines += self.nodes(body, depth + 1)
                return lines + checked_default(pad, self.expr(node.value)) + [pad + "}"]
            target = self.expr(node.value)
            lines = []
            if not re.fullmatch(r"\w+", target) and (CHECKED_JUMPS or not PLAIN_SWITCHES):
                # (the address once, for the switch and the default)
                value = target
                target = self.fresh("jump_target")
                lines.append(pad + f"{target} = {value};")
            lines += [pad + f"switch ({target})", pad + "{"]
            for values, body in node.cases:
                lines += [pad + f"case {self.emitter.code_case(value)}:" for value in values]
                lines += self.nodes(body, depth + 1)
            lines += checked_default(pad, target) + [pad + "}"]
            return lines
        raise EmitError(f"{self.function.name}: tree node {node!r}")

    def if_lines(self, node, depth):
        pad = "\t" * depth
        lines = [pad + f"if ({self.exact(node.condition)})"]
        # an if inside an if with an else takes braces, or the else would belong to the inner one
        needs_braces = bool(node.otherwise) and any(isinstance(inner, structure.If) for inner in node.then)
        lines += self.braced(node.then, depth) if needs_braces else self.body(node.then, depth)
        if node.otherwise:
            if len(node.otherwise) == 1 and isinstance(node.otherwise[0], structure.If):
                chained = self.if_lines(node.otherwise[0], depth)
                lines.append(pad + "else " + chained[0].lstrip("\t"))
                lines += chained[1:]
            else:
                lines.append(pad + "else")
                lines += self.body(node.otherwise, depth)
        return lines

    def body(self, nodes, depth):
        """The body of an if: one simple statement as it is, anything else in braces."""
        inner = self.nodes(nodes, depth + 1)
        simple = len(inner) == 1 and not inner[0].lstrip("\t").startswith(("if ", "for ", "while ", "do", "switch"))
        return inner if simple else self.wrap_braces(inner, depth)

    def braced(self, nodes, depth):
        return self.wrap_braces(self.nodes(nodes, depth + 1), depth)

    @staticmethod
    def wrap_braces(inner, depth):
        pad = "\t" * depth
        return [pad + "{"] + inner + [pad + "}"]

    # ---- the whole function ----

    def prototype(self):
        return self.emitter.definition(self.entry)

    def write(self):
        """The function's C. Written again (once emitter.shared_results is known), only its last steps run."""
        if self.written is None:
            tree, self.labels = structure.structured(self.function, self.control_name)
            self.written = self.name_controls(self.nodes(tree, 1))
        body = self.forward_results(list(self.written))
        if FLAG_CONSTANTS and self.returned is not None and self.returned[0] == "f":
            body = constant_returns(body, value_name(self.returned))
        if body and body[-1] == "\treturn;":
            body.pop()    # running off the end returns as well
        if UNREACHABLE_ENDS and self.returned is not None and body and body[-1] == "\t}":
            # (nothing follows the block that ends the body: every way out of it returns)
            body.append("\tunreachable();")
        said = self.emitter.comments.get(self.emitter.names.get(self.entry, self.function.name))
        text = (comment_lines(said) if said else []) + [self.emitter.definition(self.entry), "{"]
        # the names the code mentions, fields (after "->" or ".") aside: an unused variable z is not
        # declared because some OBJECT(...)->z is read
        declarations = self.declarations(set(re.findall(r"(?<![\w.>])[A-Za-z_]\w*", "\n".join(body))))
        text += ["\t" + line for line in declarations]
        body = list(body)
        # (a control variable keeps the name of the code it leads to, a label's, as name_controls gave it)
        renumbered(text, body, self.emitter.local_name,
                   set(self.emitter.names.values()) | set(self.emitter.local_names.values())
                   | {found for name, found in self.controls.items() if found == name})
        if self.emitter.trace:
            text.append(f"\tgame_trace(0x{self.entry:06X}u);")
        if declarations:
            text.append("")
        text += body
        text.append("}")
        said_lines = len(comment_lines(said)) if said else 0
        lines = self.named_flags(text[said_lines:])
        if FLAG_DUMMIES or FLAG_CALL_NAMES:
            lines = self.named_flag_locals(lines)
        return "\n".join(text[:said_lines] + lines) + "\n"

    def named_flag_locals(self, lines):
        """The function's code with its flag variables that are not its own results named for what they are (the
        settings FLAG_DUMMIES and FLAG_CALL_NAMES): one that only ever appears as a result a call hands back, which
        nothing reads, is ignored (ignored_2...), as the registers' are; one that something reads, whose every value
        comes from a call (the flag it hands back or returns) of callees that all name that flag the same, takes
        the name (a callee that nothing reads the flag of after the call does not count)."""
        if not self.flag_locals:
            return lines
        functions = self.emitter.entries_by_name()
        text = "\n".join(lines)
        taken = set(re.findall(r"[A-Za-z_]\w*", text))
        code = [line for line in lines[1:] if not re.match(r"\t(?:u?int\d+_t|bool|float|double) ", line)]
        renames = {}
        for value in self.flag_locals:
            name = value_name(value)
            outs, returned, writes, reads = flag_uses(code, name, functions)
            if not outs and not returned or writes:
                continue
            if not reads and not returned:
                if FLAG_DUMMIES:
                    renames[name] = free_name("ignored", taken)
            elif reads and FLAG_CALL_NAMES:
                said = set()
                for callee in outs + returned:
                    entry = functions[callee]
                    lives = self.flag_calls.get((entry, value[1]))
                    if lives is None or any(lives):
                        said.add(self.emitter.flag_names.get((entry, value[1])))
                if len(said) == 1 and None not in said:
                    wanted = said.pop()
                    if self.emitter.local_name(wanted) is not None:
                        renames[name] = free_name(wanted, taken)
            if name in renames:
                taken.add(renames[name])
        if not renames:
            return lines
        pattern = re.compile(r"(?<![\w.>])(" + "|".join(map(re.escape, renames)) + r")\b")
        return lines[:1] + [pattern.sub(lambda found: renames[found.group(1)], line) for line in lines[1:]]

    def named_flags(self, lines):
        """The function's code with its flags' variables by the names symbols.txt gives them ('flag' lines: the
        carry a routine hands back for "found", "done"), the pointer to one as p_NAME (the prototype's already)."""
        names = {flag: name for (entry, flag), name in self.emitter.flag_names.items() if entry == self.entry}
        if not names:
            return lines
        code = "\n".join(lines)
        body = "\n".join(lines[1:])    # (past the definition, which has the prototype's names: NAME, p_NAME)
        for flag, name in sorted(names.items()):
            if re.search(rf"(?<![\w.>]){re.escape(name)}\b", body):
                if (self.entry, flag) in self.emitter.flag_names_given:
                    raise EmitError(f"{self.emitter.names.get(self.entry)}: the flag name '{name}' is taken there")
                # (a name its callees give, taken here by another variable: the variable keeps the flag's name,
                # its pointer takes the prototype's)
                code = re.sub(rf"(?<![\w.>])p_{flag_name(flag)}\b", f"p_{name}", code)
                continue
            code = re.sub(rf"(?<![\w.>])(p_)?{flag_name(flag)}\b", lambda found: (found.group(1) or "") + name, code)
        return code.split("\n")

    def declarations(self, words):
        """The function's variables; of the ones that start at 0, only those its code ('words') mentions."""
        lines = []
        params = set(self.params)
        declared = {self.emitter.param_name(self.entry, value) for value in self.params}
        for value in self.results:
            if value[0] != "r":
                if value_name(value) in self.forwarded:
                    continue    # (the caller's pointer goes straight on: forward_flags)
                lines.append(f"uint32_t {value_name(value)} = *p_{value_name(value)};")
                declared.add(value_name(value))
                continue
            if not self.vars.entry_live(value[1]):
                continue    # always written before it is read: an ordinary variable
            name = self.vars.entry_name(value[1])
            if name is None:
                continue    # (what the register held at the start, which nothing reads: no variable)
            if name in self.forwarded:
                continue    # (the caller's pointer goes straight on: forward_results)
            width = self.widths.get(name, 32)
            cast = "" if width == 32 else f"({cprint.UNSIGNED[width]})"
            lines.append(f"{cprint.UNSIGNED[width]} {name} = {cast}*p_{self.emitter.param_name(self.entry, value)};")
            declared.add(name)
        if self.controls:
            lines.append("bool " + ", ".join(f"{name} = false" for name in sorted(self.controls.values())) + ";")
        flags = ordered(value for value in self.used if value[0] == "f" and value not in params
                        and value not in self.results and value_name(value) in words)
        declared |= {self.emitter.context_name(index) for index in self.emitter.context}    # (globals)
        if flags:
            lines.append("uint32_t " + ", ".join(f"{value_name(value)} = 0" for value in flags) + ";")
        self.flag_locals = [value for value in flags]
        floating = self.float_kinds()
        for bits in (8, 16, 32):
            names = sorted((name for name, width in self.widths.items()
                            if width == bits and name not in declared and name in words and name not in floating),
                           key=variable_order)
            if names:
                lines.append(f"{cprint.UNSIGNED[bits]} " + ", ".join(f"{name} = 0" for name in names) + ";")
        for bits in (8, 16, 32):
            names = [name for offset, name in sorted(self.slots.items(), reverse=True)
                     if self.slot_widths[offset] == bits and name in words]
            if names:
                lines.append(f"{cprint.UNSIGNED[bits]} " + ", ".join(f"{name} = 0" for name in names) + ";")
        for bits in (8, 16, 32, 64):
            names = [name for key, name in self.temps.items()
                     if max(self.temp_bits[key], 32 if self.temp_bits[key] == 1 else 0) == bits and name in words
                     and "temp " + key not in floating]
            if names:
                lines.append(f"{cprint.UNSIGNED[bits]} " + ", ".join(f"{name} = 0" for name in names) + ";")
        for ctype, kind in (("float", "f32"), ("double", "f64")):
            names = sorted(name for name, found in floating.items()
                           if found == kind and not name.startswith("temp ") and name in words and name not in declared)
            names += [name for key, name in self.temps.items() if floating.get("temp " + key) == kind and name in words]
            if names:
                lines.append(f"{ctype} " + ", ".join(f"{name} = 0" for name in names) + ";")
        return lines


class Emitter:
    def __init__(self, functions, signatures, names, context, needs_return_address, memory_, always, read32,
                 trace=False):
        self.memory = memory_
        self.read32 = read32    # reads the program ROM (switch tables)
        self.register_names = {}    # context register -> its name (symbols.txt)
        self.param_widths = {}      # entry -> {register: width of the parameter} (FunctionWriter)
        self.param_pointers = {}    # entry -> the registers symbols.txt says it takes pointers to a structure in
        self.param_kinds = {}       # entry -> {register: the pointer kind symbols.txt gives it} (HINTS_OVER_FAMILY)
        self.result_bits = {}       # entry -> bits of the register it returns, where narrower (cleanup.RESULT_BITS)
        self.second_entries = {}    # entry -> its other ways in (decompile.py), taken by entry_point
        self.code_addresses = {}    # address of code calls through memory slots reach -> NAME_ADDRESS
        self.case_addresses = {}    # address of code a switch on a handler's address runs -> NAME_ADDRESS
        self.replaced = {}          # function name -> the macro its definition is written with (BOARD_ORIGINAL):
                                    # something else puts its own in its place (decompile.py, replaced_functions)
        self.trampolines = {}       # entry -> (function, way in) of a function that only jumps to another
        self.flag_names = {}        # (entry, flag) -> the name symbols.txt gives the function's variable for a flag
        self.flag_names_given = set()    # ... of those, the ones a line gives (the others its callees': inherited)
        self.param_names = {}       # (entry, register) -> the name symbols.txt gives a parameter or result
        self.result_names = {}      # (entry, register) -> the name a "result" line gives what a function
                                    # nothing calls hands back
        self.local_names = {}       # (entry, "entry", "rN") -> the name symbols.txt gives what a register
                                    # holds when the function starts
        self.local_sites = {}       # (address, "rN" or "tN") -> the name symbols.txt gives what it writes
        self.split_webs = False     # every web a function reads its own variable (variables.py)
        self.missing_fields = {}    # (family or "function NAME", offset, bits) -> functions (note_missing)
        self.data_labels = {}       # program ROM address -> name of the data label symbols.txt puts there
        self.code_labels = {}       # address -> name of the code label symbols.txt puts there
        self.comments = {}          # function name -> what the C says above it (symbols.txt comment lines)
        self.shared_results = {}    # function name -> its result pointers some call gives the same variable as
                                    # another one (shared_results)
        self.replaced = {}          # function name -> the macro its definition is written with (BOARD_ORIGINAL):
                                    # something else puts its own in its place (decompile.py, replaced_functions)
        self.raw_addresses = {}     # ROM address printed as a number -> the functions that use it
        self.referenced = set()     # addresses below 0x10000 the program's instructions name (decompile.py)
        self.constants = {}         # (function name, value) -> its name (symbols.txt constant lines)
        self.constants_used = set()  # the (function name, value) of those the C printed
        self.windows = {}           # (function name, low, high) -> (macro, arguments) (symbols.txt window lines)
        self.windows_used = set()   # the (function name, low, high) of those the C printed
        self.writes = {}            # entry -> what a function may write (dataflow summaries)
        self.always = always    # entry -> what a function writes on every path (dataflow summaries)
        self.functions = functions
        self.signatures = signatures
        self.names = names
        self.context = context
        self.needs_return_address = needs_return_address
        self.trace = trace    # every function reports itself to game_trace() when it starts
        self.saved_locals = False    # a stack slot that saves a local variable is saved_NAME (slot_hint)
        self.reroll = False    # runs of one group of statements written as a loop (rerolled)
        # the same, for runs of one group of instructions (the same IR, each group's own temporaries named
        # its own way: rerolled_statements)
        self.reroll_statements = False

    def entries_by_name(self):
        """{function name: entry}"""
        if not hasattr(self, "_entries_by_name"):
            self._entries_by_name = {name: entry for entry, name in self.names.items()}
        return self._entries_by_name

    def context_name(self, index):
        """The C name of a register the whole program shares."""
        return self.register_names.get(index, register_name(index))

    def after_call(self, target, written, current, cursor):
        """restores_current's (R20, R23) states after a call to 'target' (None: not known) that may write
        the registers 'written'."""
        if not written & {20, 23}:
            return current, cursor
        inner = self.restores_current(target) if target is not None else (None, None)
        if 23 in written:
            cursor = cursor if inner[1] == "kept" else frozenset(["other"])
        if 20 in written:
            if inner[0] == "cursor":
                current = frozenset(["cursor"]) if cursor == frozenset(["same"]) else frozenset(["other"])
            elif inner[0] == "mixed":
                current = current | {"cursor"}
            else:
                current = frozenset(["other"])
        return current, cursor

    def restores_current(self, entry):
        """How a function leaves R20 (the current object) and R23 (the object loop's cursor) to its caller,
        for the names of the fields the caller reads through them afterwards: (R20, R23). R23 is "kept"
        when some way out leaves it as it came in (delete_if_off_screen changes it only when it deletes
        the object, after which its callers give the object up); R20 is "cursor" when every such way out
        sets it from R23 (mov.w R23, R20, as spawn_objects ends), "mixed" when some leave it as it came
        in or restore it."""
        if not hasattr(self, "_restores"):
            self._restores = {}
        if entry in self._restores:
            return self._restores[entry]
        self._restores[entry] = (None, None)    # a call back into itself: nothing known
        function = self.functions.get(entry)
        if function is None:
            return (None, None)
        # forward over the blocks: what R20 may hold ("same" as it came in, "cursor" = R23, "other"), and
        # whether R23 may have changed; stack slots keep what was saved in them
        start = {function.entry: (frozenset(["same"]), frozenset(["same"]))}
        pending = [function.entry]
        exits = set()
        while pending:
            label = pending.pop()
            current, cursor = start[label]
            saved = {}
            block = function.blocks[label]
            for statement in block.statements:
                if isinstance(statement, ir.SetStack) and statement.value in (ir.Reg(20), ir.Reg(23)):
                    saved[statement.offset] = current if statement.value == ir.Reg(20) else cursor
                elif isinstance(statement, ir.SetReg) and statement.index in (20, 23):
                    value = statement.value
                    if isinstance(value, ir.Stack) and value.offset in saved:
                        state = saved[value.offset]
                    elif statement.index == 20 and value == ir.Reg(23):
                        state = frozenset(["cursor"]) if cursor == frozenset(["same"]) else frozenset(["other"])
                    else:
                        state = frozenset(["other"])
                    if statement.index == 20:
                        current = state
                    else:
                        cursor = state
                elif isinstance(statement, (ir.Call, ir.Effect)):
                    written = {variable[1] for variable in self.flow.statement_writes(statement) if variable[0] == "r"}
                    target = statement.target & 0xFFFFFF \
                        if isinstance(statement, ir.Call) and statement.target is not None else None
                    current, cursor = self.after_call(target, written, current, cursor)
            if isinstance(block.end, ir.Return):
                exits.add((current, cursor))
            elif isinstance(block.end, ir.TailCall):
                # the function it goes on in returns for it: as a call and a return
                summary = self.flow.summaries.get(block.end.target)
                written = {variable[1] for variable in summary.writes if variable[0] == "r"} \
                    if summary is not None else {20, 23}
                exits.add(self.after_call(block.end.target, written, current, cursor))
            elif isinstance(block.end, ir.InterruptReturn):
                exits.add((frozenset(["other"]), frozenset(["other"])))
            for successor in block.successors():
                old = start.get(successor, (frozenset(), frozenset()))
                new = (old[0] | current, old[1] | cursor)
                if new != old:
                    start[successor] = new
                    pending.append(successor)
        kept = [current for current, cursor in exits if "same" in cursor]
        if not kept:
            result = (None, None)
        else:
            found = set().union(*kept)
            if found == {"cursor"}:
                result = ("cursor", "kept")
            elif found - {"other"}:
                result = ("mixed", "kept")
            else:
                result = (None, "kept")
        self._restores[entry] = result
        return result

    def label_text(self, label):
        """The C label for a block: the name symbols.txt gives the code there ("code" lines), when nothing
        global has it, else L_ and its address."""
        if isinstance(label, int):
            name = self.code_labels.get(memory.own_copy(label & 0xFFFFFF))
            if name is not None and self.local_name(name) is not None:
                return name
        if isinstance(label, tuple) and len(label) == 2 and label[0] == "start" and label[1] in self.names:
            # the first instruction of a function with two ways in (the other one jumps back to it)
            name = f"{self.names[label[1]]}_start"
            if self.local_name(name) is not None:
                return name
        return label_name(label)

    def code_case(self, address):
        """A switch's case for the code at 'address': its function's NAME_ADDRESS (NAMED_CODE_CASES, which the
        header then defines), or the address"""
        # (a function's name, or a label's inside one: a jump into the code of a command's handler)
        name = (self.names.get(address) or getattr(self, "code_labels", {}).get(address)) if NAMED_CODE_CASES else None
        if name is None:
            return f"0x{address:06X}u"
        # (kept apart from code_addresses, which names constants: a constant names the code it is only where the
        # program holds that code as a value, whatever switches on it)
        self.case_addresses[address] = name + "_ADDRESS"
        return self.case_addresses[address]

    def address_text(self, value):
        """(C, precedence) for a constant that is an address with a name: a variable or table (its
        NAME_ADDRESS), a data label, a cell of the text layer, a board register, a place in one of the
        board's memories; or None."""
        address = value & 0xFFFFFF
        if address != value ^ (memory.WORK_RAM_SPELLING if memory.work_ram(address) else 0):
            return None
        if memory.work_ram(address):
            if address == memory.VARIABLES:
                return "GAME_VARIABLES", cprint.PRIMARY
            if address in memory.NAMED_BASES:
                return memory.NAMED_BASES[address], cprint.PRIMARY
            first, size, count = pointers.PLAYERS
            if first <= address < first + size * count and not (address - first) % size:
                return f"PLAYER_BLOCK({(address - first) // size + 1})", cprint.PRIMARY
            for struct, (start, number) in pointers.ARRAYS.items():
                size = pointers.STRUCTS[struct]
                if start <= address < start + size * number and not (address - start) % size:
                    return f"{struct.upper()}_ADDRESS({(address - start) // size})", cprint.PRIMARY
            anchor = self.memory.anchors.get(address)
            if anchor is not None:
                # the list's head, less the offset of the link it is reached through
                return f"{anchor[0]}_ADDRESS - 0x{anchor[1]:X}u", cprint.ADD
            item = self.memory.variables.get(address)
            if item is None and address == 0x200000:
                return "WORK_RAM", cprint.PRIMARY
            if item is None:
                found = self.memory.element(self.memory.variables, address)
                if found is not None:
                    # a place inside an array (symbols.txt: var NAME[COUNT]): its address plus how far in
                    return f"{found[0].name}_ADDRESS + 0x{address - found[0].address:X}u", cprint.ADD
            return (f"{item.name}_ADDRESS", cprint.PRIMARY) if item is not None else None
        if memory.program_rom(address):
            if address < memory.ROM_NAMES_FROM and address not in self.referenced:
                return None    # (a number below it is no address, unless an instruction names it as one)
            canonical = memory.own_copy(address)
            if canonical != address and not memory.NAMED_COPIES:
                # another copy of the ROM: its own value, which may be no address at all (OutRunners' memory
                # test counts 0xFF000 bytes, the copy of vector_table's 0x03F000 in the code ROM's fourth mirror)
                return None
            item = self.memory.tables.get(canonical)
            if item is not None:
                return f"{item.name}_ADDRESS", cprint.PRIMARY
            table = pointers.record_table_name(canonical)
            if table is not None:
                # a table of records, or a column of its first record
                return (f"{table[0]}_ADDRESS", cprint.PRIMARY) if not table[2] else \
                    (f"{table[0]}_ADDRESS + 0x{table[2]:X}u", cprint.ADD)
            label = self.data_labels.get(canonical) if canonical not in PLAIN_NUMBERS else None
            after = self.memory.table_after(canonical) if label is None else None
            if after is not None:
                # the base of a table the code indexes from past its start (memory.NAMES_BEFORE_TABLES)
                return f"{after[0].name}_ADDRESS - 0x{after[1]:X}u", cprint.ADD
            if label is None and memory.NAMES_BEFORE_TABLES and after is None                     and self.memory.inside(self.memory.tables, canonical) is None:
                # ... or of the data a label names (a table of records: pcm_drums_ADDRESS - 0x6u)
                for distance in range(1, memory.NAMES_BEFORE_TABLES + 1):
                    if canonical + distance in self.data_labels:
                        return f"{self.data_labels[canonical + distance]}_ADDRESS - 0x{distance:X}u", cprint.ADD
            return (f"{label}_ADDRESS", cprint.PRIMARY) if label is not None else None
        register = self.memory.register(address)
        if register is not None:
            return register, cprint.PRIMARY
        if 0x31F000 <= address < 0x31FF00 and not address & 1:
            cell = (address - 0x31F000) // 2
            return f"TEXT_CELL({cell % 64}, {cell // 64})", cprint.PRIMARY
        for start, end, region in REGIONS:
            if start <= address < end:
                offset = address - start
                return (region, cprint.PRIMARY) if not offset else (f"{region} + 0x{offset:X}u", cprint.ADD)
        return None

    def table_interior(self, value):
        """(table, bytes into it) for an address inside a ROM table symbols.txt gives the number of elements of
        (table NAME[COUNT] TYPE), past its first element's start: a pointer the code keeps to one of its
        elements (NAMED_TABLE_INTERIORS, off by default: None); or None."""
        if not NAMED_TABLE_INTERIORS or not memory.program_rom(value):
            return None
        found = self.memory.element(self.memory.tables, value)
        return None if found is None else (found[0].name, found[1] * (found[0].bits // 8) + found[2])

    def label_before(self, value):
        """(data label, bytes into it) for an address up to 0xF bytes past the start of a piece of data
        symbols.txt labels (and before the next label), or None."""
        if not hasattr(self, "_labels"):
            self._labels = sorted(self.data_labels)
        position = bisect.bisect_right(self._labels, value) - 1
        if position < 0:
            return None
        start = self._labels[position]
        return (self.data_labels[start], value - start) if 0 < value - start <= 0xF else None

    def resolve(self, target, entry=None):
        """The function a call to 'target' runs, and the way into it: a function that is only a jump to
        another one (an entry of a table of "br" instructions) hands the call on."""
        seen = set()
        while entry is None and target in self.trampolines and target not in seen:
            seen.add(target)
            target, entry = self.trampolines[target]
        return target, entry

    def returned(self, entry):
        """The one value a function hands back, as its return value; None if it has none or several."""
        results = self.signatures[entry].results
        if RETURNED_RESULTS.get(entry) in results:
            return RETURNED_RESULTS[entry]
        return next(iter(results)) if len(results) == 1 else None

    def param_name(self, entry, value):
        """C name of a parameter or result of a function: the one symbols.txt gives the register, when no
        global takes it, else the register's."""
        if value[0] == "r":
            name = self.param_names.get((entry, value[1]))
            if name is None:
                # (no param line: what a local line calls the register where the function starts, or what a
                # result line calls what it hands back there)
                name = self.local_names.get((entry, "entry", f"r{value[1]}"),
                                            self.result_names.get((entry, value[1])))
            if name is not None and self.local_name(name) is not None:
                return name
        elif (entry, value[1]) in self.flag_names:
            return self.flag_names[(entry, value[1])]
        return value_name(value)

    def local_sites_free(self):
        """local_sites without the names something global has."""
        if not hasattr(self, "_local_sites_free"):
            self._local_sites_free = {key: name for key, name in self.local_sites.items()
                                      if self.local_name(name) is not None}
        return self._local_sites_free

    def local_name(self, name):
        """'name' for a local variable, unless something global has it already (a macro would take its
        place): then None."""
        if not hasattr(self, "_globals"):
            found = set(self.names.values()) | set(self.register_names.values()) | set(cprint.UNSIGNED.values())
            found |= set(cprint.SIGNED.values()) | GLOBAL_WORDS
            # (and the CPU's own register names, which the parameters and the variables still named after a register
            # take: a field named y would give a local the name a parameter in Y has, the Konami CPU's x, y, d)
            found |= set(getattr(cpu.current, "variable_names", {}).values())
            for items in (self.memory.variables, self.memory.tables, self.memory.hardware, self.memory.overlays,
                          getattr(self.memory, "board", {})):
                for item in items.values():
                    found |= {item.name, item.name + "_ADDRESS"}
            for items in list(self.memory.scoped.values()) + list(self.memory.scoped_overlays.values()):
                for item in items.values():
                    found |= {item.name, item.name + "_ADDRESS"}
            self._globals = found
        return None if name in self._globals or not name.isidentifier() else name

    def global_family_of(self, entry):
        """The family whose own names for the work RAM ("scoped global") 'entry' uses, or None."""
        name = self.names[entry]
        found = None
        for family in self.memory.scoped:
            if (name == family or name.startswith(family + "_")) and (found is None or len(family) > len(found)):
                found = family
        return found

    def family_of(self, entry, struct):
        """The family of functions 'entry' belongs to for the scoped fields of 'struct': the longest one
        whose name starts its name (fire_front_chase is fire_front), or None."""
        name = self.names[entry]
        found = None
        for family in self.layouts.families(struct):
            if (name == family or name.startswith(family + "_")) and (found is None or len(family) > len(found)):
                found = family
        return found

    def written_mask(self, entry, register):
        """The bits of a register a function may write."""
        mask = 0
        for variable in self.writes.get(entry, set()):
            if variable[0] == "r" and variable[1] == register:
                mask |= dict(dataflow.PARTS)[variable[2]]
        return mask

    def always_covers(self, entry, register, mask):
        """True if a function writes every part of a register that 'mask' covers on every way out."""
        written = self.always.get(entry, set())
        return all(("r", register, part) in written for part, bits in dataflow.PARTS if mask & bits)

    def always_written(self, entry, value):
        written = self.always.get(entry, set())
        if value[0] == "f":
            return value in written
        return all(("r", value[1], part) in written for part in range(3))

    def by_value(self, entry):
        """What a function takes by value: its parameters, and the value it returns when it may return
        it unchanged (a register it does not always write)."""
        signature = self.signatures[entry]
        params = set(signature.params - signature.results)
        returned = self.returned(entry)
        if returned is not None and (returned in signature.params or not self.always_written(entry, returned)):
            params.add(returned)
        return ordered(params)

    def by_pointer(self, entry):
        """The results a function hands back through pointers (when it has more than one)."""
        return ordered(self.signatures[entry].results - {self.returned(entry)})

    def prototype(self, entry):
        params = []
        if self.second_entries.get(entry):
            params.append("uint32_t entry_point")
        if entry in self.needs_return_address:
            params.append("uint32_t return_address")
        widths = self.param_widths.get(entry, {})
        for value in self.by_value(entry):
            width = widths.get(value[1], register_bits(value[1])) if value[0] == "r" else 32
            params.append(f"{cprint.UNSIGNED[width]} {self.param_name(entry, value)}")
        for value in self.by_pointer(entry):
            width = register_bits(value[1]) if value[0] == "r" else 32
            params.append(f"{cprint.UNSIGNED[width]} *p_{self.param_name(entry, value)}")
        returned = self.returned(entry)
        kind = "void" if returned is None \
            else cprint.UNSIGNED[self.result_bits.get(entry, register_bits(returned[1])) if returned[0] == "r" else 32]
        return f"{kind} {self.names[entry]}({', '.join(params) if params else 'void'})"

    def definition(self, entry):
        """The prototype a function's definition opens with: one something else puts its own in place of
        is MACRO(name) (replaced: BOARD_ORIGINAL, game/support.h)."""
        prototype = self.prototype(entry)
        name = self.names[entry]
        if name not in self.replaced:
            return prototype
        return prototype.replace(f" {name}(", f" {self.replaced[name]}({name})(", 1)

    def wrapper(self, entry):
        """A function of no parameters that calls 'entry' with zeros, for call_code()."""
        if entry in self.needs_return_address:
            raise EmitError(f"{self.names[entry]}: called through a slot, but reads its return address")
        by_value, by_pointer = self.by_value(entry), self.by_pointer(entry)
        if not by_value and not by_pointer and self.returned(entry) is None and not self.second_entries.get(entry):
            return None
        lines = comment_lines(f"How call_code() runs {self.names[entry]} from a slot that holds its address: with 0 "
                              "for what it takes, and what it hands back dropped.")
        lines += [f"static void call_{entry:06X}(void)", "{"]
        # what it hands back goes into variables named as the function names its result pointers
        if by_pointer:
            lines.append("\tuint32_t " + ", ".join(f"{self.param_name(entry, value)} = 0" for value in by_pointer) + ";")
        values = ["0"] * len(by_value) + [f"&{self.param_name(entry, value)}" for value in by_pointer]
        if self.second_entries.get(entry):
            values.insert(0, "0u")
        lines.append(f"\t{self.names[entry]}({', '.join(values)});")
        lines.append("}")
        return "\n".join(lines) + "\n"
