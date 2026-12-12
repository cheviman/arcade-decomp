# license:BSD-3-Clause
# copyright-holders:Sebastian Toyos
"""
Name:        ir.py
Description: intermediate representation of V60 code: expressions over registers, flags, memory and
             temporaries, and the statements that change them
Version:     0.3.1
Created:     11-10-2026
Modified:    10-12-2026
Author:      Sebastian Toyos

Every value is an unsigned integer of a known width in bits (1 for flags and conditions, 8, 16, 32,
64); a value narrower than its C carrier never has bits set above its width. Operators are pure, so
an expression can be moved or shared as long as the statements it reads from stay in order; memory
reads are only ever bound to a temporary first, in the order MAME's core makes them.
"""
from dataclasses import dataclass, field

MASKS = {1: 0x1, 8: 0xFF, 16: 0xFFFF, 32: 0xFFFFFFFF, 64: 0xFFFFFFFFFFFFFFFF}
FLAGS = ("z", "s", "ov", "cy")


# ---- expressions ----

@dataclass(frozen=True)
class Const:
    value: int
    bits: int = 32
    # where the value comes from when an instruction's operand names a data label for it: a Mark (marked()), else
    # None. It is no field of the dataclass: a marked constant compares, hashes and prints as the plain one, so
    # every pass decides as it does without it, and copies and pickles keep it (it is in the instance's __dict__)
    mark = None
    # True for a number the printer made by folding parts of a value (cprint.lane_whole: 0x40 added to a byte's
    # high half is 0x4000 added to the word), which is no address whatever its value. Like 'mark', no field
    number = False

    def __post_init__(self):
        object.__setattr__(self, "value", self.value & MASKS[self.bits])


@dataclass(frozen=True)
class Mark:
    """The origin of a constant that is a data label's address (the data's addresses by name): the label
    'label' (at 'address') that the operand of the instruction at 'instruction' names, 'offset' bytes past it,
    of which the constant is the 'part': "whole" (the 32-bit address), "low" (its low word) or "high" (its top
    half). It is matched by the instruction, never by the value: the lift makes it only where the listing
    names the label in that instruction's operand."""
    label: str
    address: int
    offset: int
    part: str
    instruction: int


def number(value, bits):
    """Const(value, bits) that is a number, never named as an address (Const.number)."""
    node = Const(value, bits)
    object.__setattr__(node, "number", True)
    return node


def marked(value, bits, mark):
    """Const(value, bits) carrying 'mark' (None: a plain one)."""
    node = Const(value, bits)
    if mark is not None:
        object.__setattr__(node, "mark", mark)
    return node


def marks(node):
    """The marks of the constants in an expression, in walk()'s order."""
    return [part.mark for part in walk(node) if isinstance(part, Const) and part.mark is not None]


# where the data's labels are: a fold keeps a mark only where its label's address plus its offset is still in it
CARTRIDGE = (0x200000, 0x400000)
# the parts of an address a mark can stand for, each as its value from the label's address plus the offset
PARTS = {"whole": lambda target: target, "low": lambda target: target & 0xFFFF, "high": lambda target: target >> 16,
         "page": lambda target: target & 0xFFFF0000}


def mark_holds(mark, value):
    """Whether 'value' is the part of the label's address plus the offset that the mark says it is."""
    return value == PARTS[mark.part]((mark.address + mark.offset) & MASKS[32])


def folded(value, bits, operation, operands):
    """Const(value, bits), the result of 'operation' on 'operands' (the Op's arguments, constants), with the mark
    the fold keeps: one mark only, through
      - a sum with a plain constant, or the marked one less a plain constant: its offset moves by it;
      - a cut to 16 bits or a mask of FFFFh (its low word), a shift right by 16 (its top half) or a mask of FFFF0000h
        (its page), of a whole address;
      - a widening or a cut that leaves the value as it is: the same part.
    Two marks, a mark through any other operation, a label's address plus the offset that is out of the cartridge (a
    length, as SerialCodeEnd less SerialComm_Int's address), or a result that is not that address in that part
    (mark_holds) keep nothing. With no mark among the operands it is Const(value, bits)."""
    node = Const(value, bits)
    marked = [(position, operand.mark) for position, operand in enumerate(operands)
              if isinstance(operand, Const) and operand.mark is not None]
    if len(marked) != 1:
        return node
    position, mark = marked[0]
    others = [operand.value for number, operand in enumerate(operands) if number != position]
    kept = None
    if operation in ("add", "sub") and len(operands) == 2 and isinstance(operands[1 - position], Const):
        delta = others[0] - (1 << bits) if others[0] >> (bits - 1) & 1 else others[0]
        if operation == "add":
            kept = Mark(mark.label, mark.address, mark.offset + delta, mark.part, mark.instruction)
        elif position == 0:
            kept = Mark(mark.label, mark.address, mark.offset - delta, mark.part, mark.instruction)
    elif mark.part == "whole" and (operation == "trunc" and bits == 16
                                   or operation == "and" and others == [0xFFFF]):
        kept = Mark(mark.label, mark.address, mark.offset, "low", mark.instruction)
    elif mark.part == "whole" and operation == "and" and others == [0xFFFF0000]:
        kept = Mark(mark.label, mark.address, mark.offset, "page", mark.instruction)
    elif mark.part == "whole" and operation == "shr" and position == 0 and others == [16]:
        kept = Mark(mark.label, mark.address, mark.offset, "high", mark.instruction)
    elif operation in ("zext", "trunc") and operands[0].value == value:
        kept = mark
    if kept is not None and CARTRIDGE[0] <= kept.address + kept.offset < CARTRIDGE[1] and mark_holds(kept, value):
        object.__setattr__(node, "mark", kept)
    return node


@dataclass(frozen=True)
class Reg:
    """A whole 32-bit register: 0-28, AP (29), FP (30), SP (31), or a privileged one (36 + n)."""
    index: int
    bits: int = 32


@dataclass(frozen=True)
class Flag:
    name: str
    bits: int = 1


@dataclass(frozen=True)
class EntryPoint:
    """In a function with more than one way in: which one this call took (0 the first)."""
    bits: int = 32


@dataclass(frozen=True)
class Temp:
    """A value bound by a SetTemp statement of the same instruction or function."""
    name: str
    bits: int


@dataclass(frozen=True)
class Control:
    """A variable only the C has, true or false, that steers its flow where the jumps of the code cross
    (decompiler/gotos.py): no register or flag of the CPU."""
    name: str
    bits: int = 1


@dataclass(frozen=True)
class Load:
    """Only ever the value of a SetTemp: memory is read where the statement stands."""
    address: object
    bits: int


@dataclass(frozen=True)
class Op:
    """A pure operator. 'bits' is the width of the result.

    add sub mul and or xor        result truncated to bits
    not neg                       one operand
    shl shr sar                   counts are masked like x86 does (5 bits, or 6 for 64-bit values)
    eq ne lt le ult ule           comparisons, 1 bit; lt and le are signed at the operands' width
    zext sext trunc               to 'bits'; sext takes the width to extend from as a Const second operand
    select                        (condition, if true, if false)
    carry_add overflow_add        flags of a + b + carry_in at the operands' width (operands: a, b, carry_in)
    carry_sub overflow_sub        flags of a - b - borrow_in, likewise
    helper:NAME                   one of the MAME-exact helpers of runtime/include/v60/ops.h (C emitter)
    """
    name: str
    args: tuple
    bits: int


# ---- statements ----

@dataclass
class SetTemp:
    temp: Temp
    value: object


@dataclass
class SetReg:
    index: int
    value: object


@dataclass
class SetFlag:
    name: str
    value: object


@dataclass
class Store:
    address: object
    value: object
    bits: int


@dataclass
class Effect:
    """A call with side effects the IR does not spell out (string and bit-string moves, PSW writes...)."""
    name: str
    args: tuple = field(default_factory=tuple)


@dataclass
class Call:
    """A call that comes back to the next statement: to the function at 'target', or to the code at a
    computed 'address', one of 'choices' when the analysis knows them (call and pointer tables), or one
    of the addresses the program stores in memory slot 'slot' (the displacement of "jsr [slot[Rn]]")."""
    target: int = None
    address: object = None
    choices: tuple = ()
    return_address: int = 0
    slot: int = None


# ---- how a block ends ----

@dataclass
class Goto:
    target: int


@dataclass
class Branch:
    condition: object
    target: int
    otherwise: int


@dataclass
class Switch:
    """A jump through a table: 'address' is computed, 'cases' maps each possible address to a block."""
    address: object
    cases: dict


@dataclass
class Return:
    pass


@dataclass
class InterruptReturn:
    """RETIS: back from an interrupt, with the PSW it saved; 'frame' bytes of stack are dropped."""
    frame: object


@dataclass
class TailCall:
    """Execution goes on in another function, which returns for this one; 'entry', when it is not the
    function's first instruction, is the way into it (decompile.py: functions with two ways in)."""
    target: int
    entry: int = None


@dataclass
class ComputedJump:
    """A jump to code whose address only the running program knows."""
    address: object


@dataclass(frozen=True)
class ReturnAddress:
    """The address the caller pushed: what the V60 finds at [SP] when a function starts."""
    bits: int = 32


@dataclass(frozen=True)
class Stack:
    """A stack slot: 'offset' bytes from where SP stood when the function started (0 holds the
    return address the caller pushed), read with the width it was written with."""
    offset: int
    bits: int = 32


@dataclass
class SetStack:
    offset: int
    value: object
    bits: int = 32


# ---- walking expressions ----

def children(node):
    if isinstance(node, Load):
        return (node.address,)
    if isinstance(node, Op):
        return node.args
    return ()


def walk(node):
    """'node' and every expression inside it."""
    stack = [node]
    while stack:
        current = stack.pop()
        yield current
        stack.extend(children(current))


def rebuild(node, change):
    """A copy of 'node' with 'change' applied bottom-up; 'change' returns a replacement or None."""
    if isinstance(node, Load):
        address = rebuild(node.address, change)
        node = node if address is node.address else Load(address, node.bits)
    elif isinstance(node, Op):
        args = tuple(rebuild(arg, change) for arg in node.args)
        if any(new is not old for new, old in zip(args, node.args)):
            node = Op(node.name, args, node.bits)
    replaced = change(node)
    return node if replaced is None else replaced


def statement_expressions(statement):
    """The expressions a statement reads."""
    if isinstance(statement, SetTemp):
        return [statement.value]
    if isinstance(statement, (SetReg, SetFlag, SetStack)):
        return [statement.value]
    if isinstance(statement, Store):
        return [statement.address, statement.value]
    if isinstance(statement, Effect):
        return list(statement.args)
    if isinstance(statement, Call):
        return [statement.address] if statement.address is not None else []
    if isinstance(statement, Branch):
        return [statement.condition]
    if isinstance(statement, Switch):
        return [statement.address]
    if isinstance(statement, ComputedJump):
        return [statement.address]
    if isinstance(statement, InterruptReturn):
        return [statement.frame]
    return []


def map_statement(statement, change):
    """Applies 'change' (see rebuild) to every expression a statement reads, in place."""
    def apply(value):
        return rebuild(value, change)
    if isinstance(statement, (SetTemp, SetReg, SetFlag, SetStack)):
        statement.value = apply(statement.value)
    elif isinstance(statement, Store):
        statement.address = apply(statement.address)
        statement.value = apply(statement.value)
    elif isinstance(statement, Effect):
        statement.args = tuple(apply(arg) for arg in statement.args)
    elif isinstance(statement, Call):
        if statement.address is not None:
            statement.address = apply(statement.address)
    elif isinstance(statement, Branch):
        statement.condition = apply(statement.condition)
    elif isinstance(statement, (Switch, ComputedJump)):
        statement.address = apply(statement.address)
    elif isinstance(statement, InterruptReturn):
        statement.frame = apply(statement.frame)


# an Op: the pointer to a place, or to a table of the program's data some bytes on (decompiler/table_places.py)
TABLE_PLACE = "table_place"


# ---- building helpers ----

def const(value, bits=32):
    return Const(value, bits)


def op(name, args, bits):
    return Op(name, tuple(args), bits)


def zext(value, bits):
    if value.bits == bits:
        return value
    if isinstance(value, Const):
        return folded(value.value, bits, "zext", (value,))
    return Op("zext", (value,), bits)


def trunc(value, bits):
    if value.bits == bits:
        return value
    if isinstance(value, Const):
        return folded(value.value & MASKS[bits], bits, "trunc", (value,))
    return Op("trunc", (value,), bits)


def sext(value, bits):
    """Sign-extend 'value' (of its own width) to 'bits'."""
    if value.bits == bits:
        return value
    return Op("sext", (value, Const(value.bits, 8)), bits)


def bit(value, number):
    """Bit 'number' of value, as a 1-bit value."""
    return trunc(Op("shr", (value, Const(number, 8)), value.bits), 1) if number else trunc(value, 1)


def flags_of_result(result):
    """Z and S of a result, the way MAME's SetSZ macros compute them."""
    return [SetFlag("z", Op("eq", (result, Const(0, result.bits)), 1)),
            SetFlag("s", bit(result, result.bits - 1))]
