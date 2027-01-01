"""
Name:        record_variants.py
Description: the program data's records of several sizes (a stream of commands) as records with one size, whose
             members each have a place of their own: what the code reads by its distance from a record's start
             becomes the member of the record's case, and the place past a record the record that follows it
Version:     0.1.0
Created:     01-12-2026
Modified:    01-01-2027
Author:      Sebastian Toyos

A stream of commands holds records one after another, each as long as the number it starts with says (symbols.txt's
variant lines: OutRunners' courses, a run of segments or a command). Its bytes are no structure: the same place is a
run's pitch, a stage's level or a jump's address, and the next record starts where this one's command says. Where the
game's loader makes such a kind native (memory.ROM_LINK_RECORDS), a record is a struct with the members of all its
cases and 'next', the record that follows (a jump's: where it goes), so the code has to reach each member by its name
and the next record by its pointer.

lay_out() gives each member of such a kind a place in a structure of its own, from BASE on, past anything the code
reads by its distance in the record. rewrite() follows, in each function, the registers that point into such a
record: how far from the record's start the original's register is, and which cases the record may be of, by the
tests and the jump tables on the number (each one worked out for every number there can be, not guessed). The
register the C has stays at the record's start, so its steps inside the record go (a record of a number no case
has is none of the program's: the tests are worked out for the numbers of the cases), and

  - a read at a distance from the start is the read of the member of the record's case that lies there
  - the place past the whole record, stored or handed on, is the read of 'next'
  - the step symbols.txt says gives the record that follows (a local line with the kind, at the step) reads 'next'
    there, before the case is known: what the code does with the register on each way after has to come to the
    same place (init_screen steps 6 bytes, and 2 back where the record was a stage's 4)

and from there on the kind is a native one like the others (pointers.py, emit.py). Anything else done with such a
register stops the decompile: a read where not every case it may be has that member, a place inside a record kept or
handed on, a step that leaves the record at another place than its end. A record whose case nothing in it says (what
follows a fork) is known by symbols.txt: a param or a local line's STRUCT.CASE, and STRUCT.CASE.CASE for the record
after it too; a read through a link where it is all that is known is the member of the only case that has one
there. A record nothing follows has no next (NULL): a step past one that goes on reading, where the original would
read what lies after the stream, is the data's fault, not the code's, and no check of the code can see it.
"""
from typing import NamedTuple

from v60 import ir

from . import pointers
from . import stack

BASE = 0x1000                # where a kind's members start: past any place the code reaches in a record
NUMBER = "variant_number"    # (a temporary's name: the number of a record's case, in what is worked out from it)
CONFLICT = "conflict"        # a register that is one place on a way and another on the others: nothing may read it
RECORDS = {}                 # structure -> Records (lay_out)


class Member(NamedTuple):
    """A member of a record of several sizes: where the original has it, and its place in the structure."""
    name: str
    kind: str            # (its type: u8, s16...)
    offset: int
    count: int | None    # how many of them, for an array
    target: str | None   # what it points at ("code": the address of code)
    place: int

    @property
    def bits(self):
        return int(self.kind[1:])


class Records:
    """A kind of records of several sizes: the members every record has, the cases and their own ones."""

    def __init__(self, struct, known):
        self.struct = struct
        self.cases = dict(known.variants[struct])
        self.size = known.structs[struct]       # of what every record has
        self.end = BASE
        self.names = {"next"}

        def refuse(text):
            raise SystemExit(f"ROM_LINK_RECORDS: {struct}'s cases: {text}")

        def member(name, kind, offset, count, target):
            if name in self.names:
                refuse(f"two members named {name}")
            self.names.add(name)
            return self.placed(name, kind, offset, count, target)
        declared = sorted((offset, name, kind) for (owner, offset), (name, kind) in known.fields.items()
                          if owner == struct)
        self.head = []
        for offset, name, kind in declared:
            if (struct, offset) in known.targets or (struct, offset) in known.field_arrays:
                refuse(f"{name}, which every record has, is no plain value")
            self.head.append(member(name, kind, offset, None, None))
        self.next = self.placed("next", "u32", 0, None, struct)
        by_number = {case: variant for case, variant in self.cases.items() if variant.after is None}
        members = {variant.member for variant in by_number.values()}
        self.selector = next((each for each in self.head if {each.name} == members), None)
        if self.selector is None:
            refuse("no one member every record has says which one it is")
        signed, bits = self.selector.kind[0] == "s", self.selector.bits
        if bits > 16:
            refuse(f"{self.selector.name} is wider than 16 bits")
        lowest, highest = (-(1 << (bits - 1)), (1 << (bits - 1)) - 1) if signed else (0, (1 << bits) - 1)
        self.case_of = {}                       # the number of a record -> its case
        self.members, self.jumps = {}, {}       # case -> its members; case -> the offset of its own "next"
        self.after = {}                         # case -> the case of what follows it, where one is named
        for case, variant in self.cases.items():
            if variant.after is not None:
                if variant.after in self.after:
                    refuse(f"two cases follow {variant.after}")
                self.after[variant.after] = case
                continue
            if variant.size < self.size or not lowest <= variant.low <= variant.high <= highest:
                refuse(f"{case} is shorter than what every record has, or {self.selector.name} cannot say it")
            for number in range(variant.low, variant.high + 1):
                if self.case_of.setdefault(number, case) != case:
                    refuse(f"{number} is {case} and {self.case_of[number]}")
        self.numbers = frozenset(self.case_of)
        for case, variant in self.cases.items():
            found, at = [], self.size if variant.after is None else 0
            for offset, (name, kind, count, target) in sorted((known.variant_fields.get((struct, case)) or {}).items()):
                length = int(kind[1:]) // 8 * (count or 1)
                if offset < at or offset + length > variant.size:
                    refuse(f"{case}'s {name} is not in the record, or over another member")
                at = offset + length
                if target is not None and kind != "u32":
                    refuse(f"{case}'s {name} is no 32-bit link")
                if name == "next":
                    if target != struct or count is not None or variant.end or case in self.after:
                        refuse(f"{case}'s next is no link to the record that follows")
                    self.jumps[case] = offset
                    found.append(self.next._replace(offset=offset))
                else:
                    found.append(member(name, kind, offset, count, target))
            self.members[case] = found

    def placed(self, name, kind, offset, count, target):
        """A member with the next place of the structure."""
        width = int(kind[1:]) // 8
        self.end += -self.end % width
        found = Member(name, kind, offset, count, target, self.end)
        self.end += width * (count or 1)
        return found

    def fields(self):
        """The structure's members, in the order of their places."""
        return self.head + [self.next] + [each for members in self.members.values() for each in members
                                          if each.name != "next"]

    def member_at(self, case, offset, bits, indexed):
        """The place in the structure of the member of 'case' a read of 'bits' at 'offset' from the record's start
        reaches (an element of an array of them by an index, when 'indexed'), or None."""
        for member in self.members[case]:
            width = member.bits // 8
            within = offset - member.offset
            if member.bits != bits or within < 0 or within % width or within >= width * (member.count or 1) \
                    or indexed and member.count is None:
                continue
            return member.place + within
        return None


def lay_out(known, native):
    """Makes the kinds of 'native' that have cases in 'known' (disassemble.Names) structures whose members each have
    a place of their own, in place of the places the original has them at (RECORDS keeps those)."""
    RECORDS.clear()
    for struct in sorted(set(known.variants or ()) & set(native)):
        records = RECORDS[struct] = Records(struct, known)
        for member in records.head:
            del known.fields[(struct, member.offset)]
        for member in records.fields():
            known.fields[(struct, member.place)] = (member.name, member.kind)
            if member.count is not None:
                known.field_arrays[(struct, member.place)] = member.count
            if member.target is not None:
                known.targets[(struct, member.place)] = (member.target, member.bits)
        known.structs[struct] = records.end


def hinted(text):
    """(structure, offset, the cases of the record and of those after it) for what a param or local line says a
    register points at, where that is a record of several sizes (STRUCT, STRUCT.CASE, STRUCT.CASE+OFFSET); None for
    anything else."""
    named, _, offset = text.partition("+")
    struct, *chain = named.split(".")
    if struct not in RECORDS:
        return None
    return struct, int(offset, 16) if offset else 0, tuple(chain)


class Pointer(NamedTuple):
    """A register that points into a record of several sizes."""
    kind: str
    at: int                        # how far from the record's start the original's register is
    numbers: frozenset | None      # what the record's number may be; None where nothing says even that it has one
    chain: tuple = ()              # the case symbols.txt says it is of, and those of the records after it
    ahead: bool = False            # the C's register is at the record that follows already


def evaluate(node, number, read32):
    """What 'node' is where the number of the record is 'number' (NUMBER in 'node'), or None where it depends on
    anything else but the program ROM."""
    if isinstance(node, ir.Const):
        return node.value
    if isinstance(node, ir.Temp):
        return number & ir.MASKS[node.bits] if node.name == NUMBER else None
    if isinstance(node, ir.Load):
        address = evaluate(node.address, number, read32)
        return read32(address) if address is not None and node.bits == 32 else None
    if not isinstance(node, ir.Op):
        return None
    mask = ir.MASKS[node.bits]
    args = [evaluate(arg, number, read32) for arg in node.args]
    if None in args:
        return None
    width = node.args[0].bits

    def signed(value, bits):
        return value - (1 << bits) if value >> (bits - 1) else value
    name = node.name
    if name in ("zext", "trunc", "fits"):
        return args[0] & mask
    if name == "sext":
        return signed(args[0] & ((1 << args[1]) - 1), args[1]) & mask
    if name == "neg":
        return -args[0] & mask
    if name == "not":
        return ~args[0] & mask
    if name in ("add", "sub", "mul", "and", "or", "xor"):
        left, right = args
        return {"add": left + right, "sub": left - right, "mul": left * right, "and": left & right,
                "or": left | right, "xor": left ^ right}[name] & mask
    if name in ("shl", "shr", "sar") and args[1] < node.bits:
        return (args[0] << args[1] if name == "shl" else args[0] >> args[1] if name == "shr"
                else signed(args[0], node.bits) >> args[1]) & mask
    if name in ("eq", "ne", "ult", "ule"):
        return int({"eq": args[0] == args[1], "ne": args[0] != args[1], "ult": args[0] < args[1],
                    "ule": args[0] <= args[1]}[name])
    if name in ("lt", "le"):
        left, right = (signed(arg, width) for arg in args)
        return int(left < right if name == "lt" else left <= right)
    return None


class Rewriter:
    """The rewriting of the program's functions (rewrite)."""

    def __init__(self, functions, flow, signatures, names, hints, site_hints, families, read32):
        self.functions = functions
        self.flow = flow
        self.signatures = signatures
        self.names = names
        self.hints = hints                # entry -> {register: hinted()}: the parameters
        self.site_hints = site_hints      # (instruction address, register) -> hinted()
        self.families = families          # entry -> the family of the object the function runs on
        self.reads = {}

        def read(address):
            if address not in self.reads:
                self.reads[address] = read32(address) if pointers.rom_address(address) else None
            return self.reads[address]
        self.read32 = read
        self.evaluated = {}               # (expression, numbers) -> {what it is: the numbers that make it so}
        self.handed = {}                  # entry -> {register: whether every way back leaves a record's start there}
        self.waiting = []                 # (caller, where, callee, register): what a call line says the callee hands back

    def refuse(self, text, statement=None):
        origin = getattr(statement if statement is not None else self.statement, "origin", None)
        raise SystemExit(f"ROM_LINK_RECORDS: {self.names[self.entry]}: {text}"
                         + (f" (at {origin:06X})" if origin is not None else ""))

    # ---- the numbers ----

    @staticmethod
    def possible(pointer):
        """The numbers of the cases the record 'pointer' points into may have."""
        return RECORDS[pointer.kind].numbers if pointer.numbers is None else pointer.numbers

    def by_value(self, node, numbers):
        """{what 'node' is: the numbers of 'numbers' that make it so}, or None where it does not depend on the
        number alone."""
        key = node, numbers
        if key not in self.evaluated:
            found = {}
            for number in numbers:
                value = evaluate(node, number, self.read32)
                if value is None:
                    found = None
                    break
                found.setdefault(value, set()).add(number)
            self.evaluated[key] = None if found is None else {value: frozenset(of) for value, of in found.items()}
        return self.evaluated[key]

    def in_numbers(self, node, state):
        """(the register of the record whose number 'node' is worked out from, 'node' with that number in it), or
        None where it is worked out from anything else."""
        pointers_, facts = state
        registers = set()

        def change(part):
            key = ("r", part.index) if isinstance(part, ir.Reg) else ("t", part.name) if isinstance(part, ir.Temp) \
                else None
            if key in facts:
                registers.add(facts[key][0])
                return facts[key][1]
            if isinstance(part, ir.Load):
                found = self.reached(part, state)
                if found is not None and found[0] is not None:
                    register, pointer, offset, rest = found
                    selector = RECORDS[pointer.kind].selector
                    if not rest and not pointer.ahead and not pointer.chain and offset == selector.offset \
                            and part.bits == selector.bits:
                        registers.add(register)
                        return ir.Temp(NUMBER, selector.bits)
            return None
        changed = ir.rebuild(node, change)
        if len(registers) != 1:
            return None
        register = registers.pop()
        if register not in pointers_ or pointers_[register] == CONFLICT:
            return None
        return register, changed

    # ---- the places ----

    @staticmethod
    def terms(node):
        """(the terms of a sum, the constant in it) of the address 'node'."""
        found, constant = [], 0
        pending = [(node, 1)]
        while pending:
            part, sign = pending.pop()
            while isinstance(part, ir.Op) and part.name in ("zext", "fits", "trunc") and part.bits >= 32 \
                    and part.args[0].bits >= 32:
                part = part.args[0]
            if isinstance(part, ir.Op) and part.name in ("add", "sub") and part.bits == 32:
                pending += [(part.args[1], -sign if part.name == "sub" else sign), (part.args[0], sign)]
            elif isinstance(part, ir.Const):
                constant += sign * part.value
            else:
                found.append((part, sign))
        constant &= 0xFFFFFFFF
        return found, constant - (1 << 32 if constant >> 31 else 0)

    def pointed(self, node, state):
        """(the register, or None for a link read where it is used; its Pointer) of 'node', a term of an address,
        where it points into a record of several sizes; None otherwise."""
        if isinstance(node, ir.Reg):
            found = state[0].get(node.index)
            if found == CONFLICT:
                self.refuse(f"R{node.index} is a place in a record on one way here and another place on another")
            return (node.index, found) if found is not None else None
        kind = self.link_kind(node, state)
        return (None, Pointer(kind, 0, None)) if kind is not None else None

    def link_kind(self, node, state):
        """The kind of the records of several sizes the 32-bit read 'node' is a link to: a member of such a record,
        or a place symbols.txt says points at one; else None."""
        while isinstance(node, ir.Op) and node.name in ("zext", "fits") and node.bits >= 32:
            node = node.args[0]
        if not isinstance(node, ir.Load) or node.bits != 32:
            return None
        found = self.reached(node, state)
        if found is not None:
            _register, pointer, offset, rest = found
            _hops, place = self.member(pointer, offset, 32, bool(rest))
            target = next((each.target for each in RECORDS[pointer.kind].fields()
                           if each.place <= place < each.place + each.bits // 8 * (each.count or 1)), None)
            return target if target in RECORDS else None
        target = pointers.kind_of(node, self.context, {})
        return target[0] if target is not None and target[0] in RECORDS and target[1] == 0 else None

    def reached(self, load, state):
        """(the register or None, its Pointer, how far from the record's start, the terms an index adds) of the
        memory 'load' reads where it is in a record of several sizes; None otherwise."""
        terms, constant = self.terms(load.address)
        found = [(term, self.pointed(term, state)) for term, sign in terms if sign > 0
                 and isinstance(term, (ir.Reg, ir.Load))]
        found = [(term, held) for term, held in found if held is not None]
        if not found:
            return None
        if len(found) > 1 or any(sign < 0 for _term, sign in terms):
            self.refuse("an address made of more than one pointer, or with one taken off")
        base, (register, pointer) = found[0]
        rest = [term for term, _sign in terms if term is not base]
        return register, pointer, pointer.at + constant, rest

    def member(self, pointer, offset, bits, indexed):
        """(how many records on, the member's place in the structure) for a read of 'bits' 'offset' bytes from the
        start of the record 'pointer' points into."""
        records, chain, hops = RECORDS[pointer.kind], pointer.chain, 0
        while len(chain) > 1 and offset >= records.cases[chain[0]].size:
            offset -= records.cases[chain[0]].size
            chain, hops = chain[1:], hops + 1
        if not indexed and (not chain or records.cases[chain[0]].after is None):
            for member in records.head:
                if (member.offset, member.bits) == (offset, bits):
                    return hops, member.place
        if chain:
            found = {records.member_at(chain[0], offset, bits, indexed)}
        elif pointer.numbers is not None:
            found = {records.member_at(case, offset, bits, indexed)
                     for case in {records.case_of[number] for number in pointer.numbers}}
        else:
            # (nothing says which case the record is of: the member of the only one that has one there)
            found = {records.member_at(case, offset, bits, indexed) for case in records.cases} - {None}
        if len(found) != 1 or None in found:
            which = ".".join(chain) if chain else "any" if pointer.numbers is None else \
                ", ".join(sorted({records.case_of[number] for number in pointer.numbers}))
            self.refuse(f"{bits} bits read {offset} bytes into a {pointer.kind} ({which}), which is no one member")
        return hops, found.pop()

    def ends(self, pointer, at):
        """True when 'at' bytes from the start of the record 'pointer' points into is where the record that follows
        starts, in each case it may be of; once the C is at the next record, in those something follows."""
        records = RECORDS[pointer.kind]
        cases = {pointer.chain[0]} if pointer.chain else {records.case_of[number] for number in self.possible(pointer)}
        followed = {case for case in cases if not records.cases[case].end}
        return (pointer.ahead or cases == followed) and all(
            records.cases[case].size == at and case not in records.jumps for case in followed)

    @staticmethod
    def next_of(base, kind):
        return ir.Load(ir.op("add", (base, ir.Const(RECORDS[kind].next.place, 32)), 32), 32)

    def settled(self, pointer):
        """'pointer' as a pointer to a record's start where the C's register is at one: the original's at the
        record's start, or past its end where the C is at the next already; None otherwise."""
        if pointer.ahead:
            return Pointer(pointer.kind, 0, None) if self.ends(pointer, pointer.at) else None
        return pointer if pointer.at == 0 else None

    def place(self, register, pointer, at):
        """The C's value for the place 'at' bytes from the start of the record 'pointer' points into, of which
        'register' holds the start (or, ahead, the next one's)."""
        if not pointer.ahead and at == 0:
            return ir.Reg(register)
        if not self.ends(pointer, at):
            self.refuse(f"a place {at} bytes into a {pointer.kind}, which is not where the record ends")
        return ir.Reg(register) if pointer.ahead else self.next_of(ir.Reg(register), pointer.kind)

    def convert(self, node, state):
        """'node' with its reads of records of several sizes as reads of their members, and the places in them as
        pointers to whole records."""
        if isinstance(node, ir.Load):
            found = self.reached(node, state)
            if found is None:
                address = self.convert(node.address, state)
                return node if address is node.address else ir.Load(address, node.bits)
            register, pointer, offset, rest = found
            if pointer.ahead:
                # (the C is at the next record already: only a jump's own next is that)
                records = RECORDS[pointer.kind]
                if node.bits == 32 and not rest and pointer.numbers is not None \
                        and all(records.jumps.get(records.case_of[number]) == offset for number in pointer.numbers):
                    return ir.Reg(register)
                self.refuse(f"a read of a {pointer.kind} once the register is at the next one")
            if register is not None:
                base = ir.Reg(register)
            else:
                base = next(self.convert(term, state) for term, _sign in self.terms(node.address)[0]
                            if isinstance(term, ir.Load) and self.link_kind(term, state) is not None)
            hops, place = self.member(pointer, offset, node.bits, bool(rest))
            for _ in range(hops):
                base = self.next_of(base, pointer.kind)
            address = ir.op("add", (base, ir.Const(place, 32)), 32)
            for term in rest:
                address = ir.op("add", (address, self.convert(term, state)), 32)
            return ir.Load(address, node.bits)
        if isinstance(node, ir.Reg) or isinstance(node, ir.Op) and node.name in ("add", "sub") and node.bits == 32:
            terms, constant = self.terms(node)
            held = [(term, self.pointed(term, state)) for term, sign in terms if isinstance(term, ir.Reg)]
            held = [(term, found) for term, found in held if found is not None]
            if held:
                if len(terms) != 1 or terms[0][1] < 0:
                    self.refuse("a place in a record moved by what is no constant")
                register, pointer = held[0][1]
                return self.place(register, pointer, pointer.at + constant)
        if isinstance(node, ir.Op):
            args = tuple(self.convert(arg, state) if not isinstance(arg, int) else arg for arg in node.args)
            if any(new is not old for new, old in zip(args, node.args)):
                return ir.Op(node.name, args, node.bits)
        return node

    # ---- the statements ----

    def changed(self, statement, state, commit):
        """The expressions 'statement' reads, converted; put in the statement when 'commit'."""
        if isinstance(statement, (ir.SetTemp, ir.SetReg, ir.SetFlag, ir.SetStack)):
            found = [self.convert(statement.value, state)]
            if commit:
                statement.value = found[0]
        elif isinstance(statement, ir.Store):
            found = [self.convert(statement.address, state), self.convert(statement.value, state)]
            if commit:
                statement.address, statement.value = found
        elif isinstance(statement, ir.Effect):
            found = [self.convert(arg, state) for arg in statement.args]
            if commit:
                statement.args = tuple(found)
        elif isinstance(statement, ir.Branch):
            found = [self.convert(statement.condition, state)]
            if commit:
                statement.condition = found[0]
        elif isinstance(statement, (ir.Switch, ir.ComputedJump, ir.Call)) and statement.address is not None:
            found = [self.convert(statement.address, state)]
            if commit:
                statement.address = found[0]
        else:
            found = []
        return found

    def step(self, statement, state, commit=False):
        """What 'statement' does to 'state' (changed in place); False when the C has nothing of it."""
        self.statement = statement
        held, facts = state
        if isinstance(statement, ir.SetReg):
            index = statement.index
            hint = self.site_hints.get((getattr(statement, "origin", None), index))
            terms, constant = self.terms(statement.value)
            pointer = held.get(index)
            if isinstance(pointer, Pointer) and terms == [(ir.Reg(index), 1)]:
                # (its own step)
                facts.pop(("r", index), None)
                if hint is None:
                    held[index] = pointer._replace(at=pointer.at + constant)
                    return False
                if hint != (pointer.kind, 0, ()) or pointer.ahead:
                    self.refuse(f"a step to the {pointer.kind} that follows where the register is at it, or symbols.txt "
                                "says another kind")
                held[index] = pointer._replace(at=pointer.at + constant, ahead=True)
                if commit:
                    statement.value = self.next_of(ir.Reg(index), pointer.kind)
                return True
            number = self.in_numbers(statement.value, state)
            linked = self.link_kind(statement.value, state)
            value, = self.changed(statement, state, commit)
            facts.pop(("r", index), None)
            for key in [key for key, (register, _value) in facts.items() if register == index]:
                del facts[key]
            held.pop(index, None)
            # (a jump's next, where the C is at the next record already)
            same = value == ir.Reg(index) and isinstance(pointer, Pointer)
            copied = value.index if isinstance(value, ir.Reg) and not same else None
            if hint is not None:
                if hint[1]:
                    self.refuse(f"symbols.txt says a place into a {hint[0]}, not its start")
                held[index] = Pointer(hint[0], 0, None, hint[2])
            elif linked is not None:
                held[index] = Pointer(linked, 0, None)
            elif same:
                held[index] = Pointer(pointer.kind, 0, None)
            elif isinstance(held.get(copied), Pointer):
                held[index] = Pointer(held[copied].kind, 0, None)
            elif self.past(statement.value, state) is not None:
                held[index] = Pointer(self.past(statement.value, state), 0, None)
            elif number is not None and number[0] != index and self.by_value(
                    number[1], self.possible(held[number[0]])) is not None:
                facts[("r", index)] = number
            return not same
        if isinstance(statement, ir.SetTemp):
            number = self.in_numbers(statement.value, state)
            self.changed(statement, state, commit)
            facts.pop(("t", statement.temp.name), None)
            if number is not None and self.by_value(number[1], self.possible(held[number[0]])) is not None:
                facts[("t", statement.temp.name)] = number
            return True
        if isinstance(statement, ir.Call):
            self.call(statement, state)
            self.changed(statement, state, commit)
            return True
        self.changed(statement, state, commit)
        if isinstance(statement, ir.Effect):
            for variable in self.flow.statement_writes(statement):
                if variable[0] == "r":
                    self.forget(variable[1], state)
        return True

    def past(self, value, state):
        """The kind of the records 'value', a register's place moved by a constant, is the start of one of."""
        terms, _constant = self.terms(value)
        if len(terms) != 1 or not isinstance(terms[0][0], ir.Reg):
            return None
        found = state[0].get(terms[0][0].index)
        return found.kind if isinstance(found, Pointer) else None

    def forget(self, index, state):
        held, facts = state
        held.pop(index, None)
        facts.pop(("r", index), None)
        for key in [key for key, (register, _value) in facts.items() if register == index]:
            del facts[key]

    def call(self, statement, state):
        """A call: each function it may go to gets the records it takes as it says, and gives back what symbols.txt
        says of the call."""
        held, facts = state
        targets = self.flow.call_targets(statement)
        # (the numbers that lead to each function, where the call goes by the record's)
        chosen = {}
        if statement.address is not None:
            number = self.in_numbers(statement.address, state)
            found = self.by_value(number[1], self.possible(held[number[0]])) if number is not None else None
            if found is not None:
                chosen = {(number[0], address & 0xFFFFFF): numbers for address, numbers in found.items()}
        for target in targets:
            self.hand(target, state, chosen)
        origin = getattr(statement, "origin", None)
        written = {variable[1] for variable in self.flow.statement_writes(statement) if variable[0] == "r"}
        for index in written:
            pointer = held.get(index)
            hint = self.site_hints.get((origin, index))
            self.forget(index, state)
            if hint is None:
                if pointer is not None:
                    held[index] = CONFLICT
                continue
            if hint[1]:
                self.refuse(f"symbols.txt says the call hands back a place into a {hint[0]}, not its start")
            for target in targets:
                self.waiting.append((self.entry, statement, target, index))
            held[index] = Pointer(hint[0], 0, None, hint[2])

    def hand(self, target, state, chosen):
        """What 'target' takes in the registers that point into records of several sizes."""
        said = self.hints.get(target, {})
        for value in self.signatures[target].params if target in self.signatures else ():
            if value[0] != "r":
                continue
            found, hint = state[0].get(value[1]), said.get(value[1])
            if found == CONFLICT:
                self.refuse(f"{self.names[target]} takes R{value[1]}, a place in a record on one way here and another "
                            "place on another")
            if found is None and hint is not None:
                self.refuse(f"{self.names[target]} takes a {hint[0]} in R{value[1]}, which here is none known")
            if found is None:
                continue
            kind, offset, chain = hint if hint is not None else (found.kind, 0, ())
            right = kind == found.kind and (found.at == offset and not found.ahead
                                            or offset == 0 and self.settled(found) is not None)
            if right and chain:
                records = RECORDS[kind]
                numbers = chosen.get((value[1], target), self.possible(found))
                cases = {found.chain[0]} if found.chain else {records.case_of[number] for number in numbers}
                right = cases == {chain[0]}
            if not right:
                self.refuse(f"{self.names[target]} takes another place, or another case, of a {found.kind} in "
                            f"R{value[1]}")

    def leaves_caller(self, entry):
        """True when the function returns for its caller too on every way back (stack.LEFT_CALLER)."""
        def leaves(block):
            last = next((statement for statement in reversed(block.statements)
                         if isinstance(statement, ir.SetReg) and statement.index == stack.LEFT_CALLER), None)
            return last is not None and isinstance(last.value, ir.Const) and last.value.value != 0
        return all(isinstance(block.end, ir.Return) and leaves(block)
                   for block in self.functions[entry].blocks.values() if not block.successors())

    # ---- the functions ----

    @staticmethod
    def narrowed(state, register, numbers):
        held = dict(state[0])
        held[register] = held[register]._replace(numbers=numbers)
        return held, dict(state[1])

    def ways(self, end, state):
        """[(the block it goes to, the state there)] for the end of a block."""
        self.statement = end
        if isinstance(end, ir.Branch):
            wanted = {end.target: lambda value: value != 0, end.otherwise: lambda value: value == 0}
            tested = end.condition
        elif isinstance(end, ir.Switch):
            wanted = {}
            for address, label in end.cases.items():
                wanted.setdefault(label, set()).add(address)
            wanted = {label: addresses.__contains__ for label, addresses in wanted.items()}
            tested = end.address
        else:
            return None
        number = self.in_numbers(tested, state)
        if number is None or len(wanted) < 2 and isinstance(end, ir.Branch) or state[0][number[0]].chain:
            return None
        found = self.by_value(number[1], self.possible(state[0][number[0]]))
        if found is None:
            return None
        ways = []
        for label, test in wanted.items():
            numbers = frozenset().union(*(of for value, of in found.items() if test(value)))
            if numbers:
                ways.append((label, self.narrowed(state, number[0], numbers)))
        return ways

    def merged(self, old, new):
        """The state where two ways meet."""
        held, facts, moved_on = {}, {}, set()
        for index in old[0].keys() & new[0].keys():
            one, other = old[0][index], new[0][index]
            if one == other:
                held[index] = one
                continue
            if CONFLICT in (one, other) or one.kind != other.kind:
                held[index] = CONFLICT
                continue
            if one[:2] == other[:2] and one[3:] == other[3:]:
                held[index] = one._replace(numbers=None if None in (one.numbers, other.numbers)
                                           else one.numbers | other.numbers)
                continue
            # (the registers are at the next record: what was worked out from the last one's number is no more)
            moved_on.add(index)
            first, second = self.settled(one), self.settled(other)
            held[index] = CONFLICT if first is None or second is None else \
                Pointer(one.kind, 0, None, first.chain if first.chain == second.chain else ())
        for key in old[1].keys() & new[1].keys():
            if old[1][key] == new[1][key] and old[1][key][0] not in moved_on \
                    and isinstance(held.get(old[1][key][0]), Pointer):
                facts[key] = old[1][key]
        return held, facts

    def function(self, entry):
        """Follows the records in a function, and rewrites it."""
        function = self.functions[entry]
        self.entry, self.statement = entry, None
        # (the structures the context registers point at, where the function never sets them itself)
        own = {statement.index for block in function.blocks.values() for statement in block.statements
               if isinstance(statement, ir.SetReg)}
        family = self.families.get(entry)
        self.context = {index: (kind if index not in pointers.OWN_REGISTERS or family is None
                                else kind[:2] + (family,))
                        for index, kind in pointers.CONTEXT_KINDS.items() if index not in own}
        taken = {value[1] for value in self.signatures[entry].params if value[0] == "r"}
        state = ({index: Pointer(kind, at, None, chain)
                  for index, (kind, at, chain) in self.hints.get(entry, {}).items() if index in taken}, {})
        start = {function.entry: state}
        pending = [function.entry]
        while pending:
            label = pending.pop()
            state = dict(start[label][0]), dict(start[label][1])
            block = function.blocks[label]
            for statement in block.statements:
                self.step(statement, state)
            ways = self.ways(block.end, state)
            for successor, after in ways if ways is not None else [(each, state) for each in block.successors()]:
                if successor not in start:
                    start[successor] = dict(after[0]), dict(after[1])
                    pending.append(successor)
                    continue
                merged = self.merged(start[successor], after)
                if merged != start[successor]:
                    start[successor] = merged
                    pending.append(successor)
        results = {value[1] for value in self.signatures[entry].results if value[0] == "r"}
        handed = {}
        for label, state in start.items():
            state = dict(state[0]), dict(state[1])
            block = function.blocks[label]
            block.statements[:] = [statement for statement in block.statements if self.step(statement, state, True)]
            end = self.statement = block.end
            if isinstance(end, ir.TailCall):
                self.hand(end.target, state, {})
            elif end is not None:
                self.changed(end, state, True)
            if isinstance(end, (ir.Return, ir.TailCall, ir.InterruptReturn)):
                for index in results:
                    found = state[0].get(index)
                    if isinstance(end, ir.TailCall):
                        found = None
                    elif found is not None and (found == CONFLICT or self.settled(found) is None):
                        self.refuse(f"R{index} handed back as a place in a record that is not its start")
                    handed[index] = handed.get(index, True) and found is not None
        self.handed[entry] = handed


def rewrite(functions, flow, signatures, names, hints, site_hints, families, read32):
    """Rewrites the program's functions for the kinds of RECORDS. 'hints' (entry -> {register: hinted()}) is what
    symbols.txt says a parameter points at, 'site_hints' ((instruction address, register) -> hinted()) a variable
    written there; 'names' the functions' names, 'families' the family of the object each one runs on, 'read32' (an
    address) the program ROM."""
    rewriter = Rewriter(functions, flow, signatures, names, hints, site_hints, families, read32)
    for entry in functions:
        rewriter.function(entry)
    for caller, statement, target, index in rewriter.waiting:
        rewriter.entry = caller
        if not rewriter.handed.get(target, {}).get(index) and not rewriter.leaves_caller(target):
            rewriter.refuse(f"{names[target]} does not hand back the start of a record in R{index}", statement)
