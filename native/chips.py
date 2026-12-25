"""
Name:        chips.py
Description: the board's multiplier and divider (Sega's 315-5248 and 315-5249) said as what they do: a * b, a / b
Version:     0.1.0
Created:     24-12-2026
Modified:    24-12-2026
Author:      Sebastian Toyos

A program writes two numbers to the multiplier and reads their product; it writes a dividend, writes a divisor at the place
that starts the division, and reads the quotient and the remainder. Each register is a variable of the function here, and
then what was written is said where the result is read. What a function finds in a register already, written by the one that
calls it, is a parameter of its own (named by the profile's CHIP_PARAMETERS).

The profile's ARITHMETIC_CHIPS = {"multiplier": address, "divider": address}.
"""
from . import tree, value as v
from .flow import Flow
from .program import change_values, statements, values
from .webs import Webs, forward, rename

A, B, DIVIDEND, HIGH, LOW, DIVISOR, QUOTIENT, REMAINDER, LONG_QUOTIENT = (
    "chip factor a", "chip factor b", "chip dividend", "chip dividend high", "chip dividend low", "chip divisor", "chip quotient",
    "chip remainder", "chip long quotient")
KINDS = {A: (16, True), B: (16, True), DIVIDEND: (32, True), HIGH: (16, True), LOW: (16, False), DIVISOR: (16, True),
         QUOTIENT: (16, True), REMAINDER: (16, True), LONG_QUOTIENT: (32, False)}
CALLED = {A: "factor", B: "factor", DIVIDEND: "dividend", HIGH: "dividend_high", LOW: "dividend_low", DIVISOR: "divisor",
          QUOTIENT: "quotient", REMAINDER: "remainder", LONG_QUOTIENT: "quotient"}


def register(name):
    return v.leaf(*KINDS[name], ("local", name))


JOINED = v.leaf(32, True, ("made", "join"), register(HIGH), register(LOW))


class Chips:
    def __init__(self, program, multiplier, divider, parameters, never=()):
        """'parameters': {function: {register: name}} of what it finds in one; 'never': the (function, register) that a way
        the program does not take would find"""
        self.program, self.multiplier, self.divider = program, multiplier, divider
        self.parameters, self.never = parameters, set(never)

    def address(self, value):
        """The number of a register's address, or None"""
        if value[0] == "c":
            return value[2]
        if value[0] == "leaf" and value[3][0] == "number":
            symbol = self.program.symbols.names.get(value[3][1])
            return symbol.address if symbol else self.program.symbols.addresses.get(value[3][1])
        if value[0] == "add":
            a, b = self.address(value[2]), self.address(value[3])
            return None if a is None or b is None else a + b & 0xFFFFFFFF
        return None

    def place(self, value):
        """(the chip, the offset) of an access, or None"""
        at = self.address(value)
        if at is None:
            return None
        for name, start, size in (("multiplier", self.multiplier, 8), ("divider", self.divider, 32)):
            if start <= at < start + size:
                return name, at - start
        return None

    # ---- a function's writes and reads ----

    def read(self, part):
        """What a read of a register gives, or None if 'part' is not one"""
        if part[0] != "leaf" or part[3][0] != "read" or not part[3][1].startswith(("io_read", "mem_read")):
            return None
        found = self.place(part[4][0])
        if found is None:
            return None
        chip, offset = found
        bits = part[1]
        if chip == "multiplier":
            product = v.make("mul", v.sext(register(A), 32), v.sext(register(B), 32))
            return v.cut(product, (8 - offset) * 8 - bits, bits)
        for at, name in ((8, QUOTIENT), (10, REMAINDER)):
            if at <= offset and offset + bits // 8 <= at + 2:
                return v.cut(register(name), (at + 2 - offset) * 8 - bits, bits)
        raise SyntaxError(f"the divider read at {offset} for {bits} bits")

    def write(self, part):
        """The statements a write to a register is, or None"""
        if part[0] != "leaf" or part[3][0] != "call" or not part[3][1].startswith(("io_write", "mem_write")):
            return None
        found = self.place(part[4][0])
        if found is None:
            return None
        chip, offset = found
        bits = int(part[3][1].split("write")[1])
        value = v.trunc(part[4][1], bits)
        if chip == "multiplier":
            if bits != 16 or offset > 2:
                raise SyntaxError(f"the multiplier written at {offset} with {bits} bits")
            return [tree.Set("=", register(A if offset == 0 else B), value)]
        out, mode = [], offset & 0x18
        offset &= 7
        for at, one in ((offset, value),) if bits == 16 else ((offset, v.cut(value, 16, 16)), (offset + 2, v.cut(value, 0, 16))):
            if bits == 32 and offset == 0:
                whole = register(DIVIDEND)
                out = [tree.Set("=", whole, value), tree.Set("=", register(HIGH), v.cut(whole, 16, 16)),
                       tree.Set("=", register(LOW), v.cut(whole, 0, 16))]
            elif at == 4:
                out.append(tree.Set("=", register(DIVISOR), one))
            elif at in (0, 2):
                out.append(tree.Set("=", register(HIGH if at == 0 else LOW), one))
            else:
                raise SyntaxError(f"the divider written at {at}")
        if mode == 0x10:
            both = JOINED, register(DIVISOR)
            out += [tree.Set("=", register(QUOTIENT), v.leaf(16, True, ("made", "divide"), *both)),
                    tree.Set("=", register(REMAINDER), v.leaf(16, True, ("made", "remainder_of"), *both))]
        elif mode == 0x18:
            # (its quotient has 32 bits, and takes the remainder's place)
            whole = v.leaf(32, False, ("made", "divide_long"), JOINED, v.zext(register(DIVISOR), 32))
            out += [tree.Set("=", register(LONG_QUOTIENT), whole),
                    tree.Set("=", register(QUOTIENT), v.cut(register(LONG_QUOTIENT), 16, 16)),
                    tree.Set("=", register(REMAINDER), v.cut(register(LONG_QUOTIENT), 0, 16))]
        return out

    def lower(self, function):
        """Whether the function uses the chips; its registers are variables from here on"""
        used = []

        def say(value):
            def change(part):
                made = self.read(part)
                if made is not None:
                    used.append(1)
                return made
            new = v.replace(value, change)
            return v.simple(new) if new is not value else value

        def body(block):
            out = []
            for statement in block:
                if type(statement) is tree.For:
                    change_values(statement.start, say)
                    change_values(statement.step, say)
                change_values(statement, say)
                made = self.write(statement.value) if type(statement) is tree.Do else None
                if made is not None:
                    used.append(1)
                    out += made
                    continue
                from .program import inner_blocks
                for inner in inner_blocks(statement):
                    inner[:] = body(inner)
                out.append(statement)
            return out
        function.body[:] = body(function.body)
        if used:
            function.locals.update(KINDS)
        return bool(used)

    # ---- from one function to another ----

    def run(self):
        program = self.program
        users = {name for name, function in program.functions.items() if self.lower(function)}
        finds, leaves = {name: set() for name in program.functions}, {name: set() for name in program.functions}
        self.finds, self.leaves = finds, leaves
        flows = {name: ChipFlow(function, self) for name, function in program.functions.items()}
        changed = True
        while changed:
            changed = False
            for name, flow in flows.items():
                found = {one for one in flow.live_at_start() & set(KINDS) if (name, CALLED[one]) not in self.never}
                left = set().union(*(flow.writes(point) for point in flow.points)) & set(KINDS)
                if found != finds[name] or left != leaves[name]:
                    finds[name], leaves[name] = found, left
                    changed = True
        # (what a call may have left there, a caller must not read)
        for name, function in program.functions.items():
            if not (users & {name} or finds[name]) and not any(finds[called] for called in self.called(function)):
                continue
            reaching = Webs(function, [one for one in KINDS], flows[name]) if name in users else None
            if reaching is None:
                function.locals.update(KINDS)
                reaching = Webs(function, list(KINDS), flows[name])
            for point in reaching.flow.points:
                for one in reaching.reads[point.index]:
                    for index in reaching.found(point, one):
                        if index >= 0 and reaching.may_keep(reaching.flow.points[index], one):
                            print(f"{name}: {one} read after a call that may write it")
        self.found = {}
        for name, function in program.functions.items():
            found = finds[name]
            if {HIGH, LOW} <= found:
                found = found - {HIGH, LOW} | {DIVIDEND}
            self.found[name] = []
            for one in sorted(found):
                called = self.parameters.get(name, {}).get(CALLED[one], CALLED[one])
                self.found[name].append((one, called))
        for name, function in program.functions.items():
            self.pass_on(function)
        for name, function in program.functions.items():
            first = []
            for one, called in self.found[name]:
                bits, signed = KINDS[one]
                function.params.append((tree.Type(("" if signed else "u") + f"int{bits}_t", 0), called))
                function.locals[called] = (bits, signed)
                whole = v.leaf(bits, signed, ("local", called))
                first += [tree.Set("=", register(one), whole)] if one != DIVIDEND else [
                    tree.Set("=", register(HIGH), v.cut(whole, 16, 16)), tree.Set("=", register(LOW), v.cut(whole, 0, 16))]
            function.body[:0] = first
        program.sign()
        for name, function in program.functions.items():
            if set(function.locals) & set(KINDS):
                self.say(function)

    def called(self, function):
        return {part[3][1] for statement in statements(function.body) for value in values(statement) for part in v.walk(value)
                if part[0] == "leaf" and part[3][0] == "call" and part[3][1] in self.program.functions}

    def pass_on(self, function):
        """Hands each function that finds something in a register what is there"""
        def change(part):
            if part[0] == "leaf" and part[3][0] == "call" and self.found.get(part[3][1]):
                function.locals.update(KINDS)
                kids = [v.replace(kid, change) for kid in part[4]]
                there = [JOINED if one == DIVIDEND else register(one) for one, _ in self.found[part[3][1]]]
                return part[:4] + (tuple(kids + there),)
            return None
        for statement in statements(function.body):
            change_values(statement, lambda value: v.replace(value, change))

    # ---- what was written, where the result is read ----

    def say(self, function):
        """The registers' variables, each write a variable of its own, gone where what they have can be said instead"""
        webs = Webs(function, list(KINDS))
        names = {}

        def name_of(root):
            if root not in names:
                names[root] = f"{root[1]} {len(names)}"
                function.locals[names[root]] = KINDS[root[1]]
            return names[root]
        rename(webs, name_of)
        self.own = own = set(names.values())
        halves = {name for name in own if name.rsplit(" ", 1)[0] in (HIGH, LOW)}
        for some in (halves, own):
            forward(function, some, always=short)
            for statement in statements(function.body):
                change_values(statement, lambda value: v.simple(v.replace(value, said)))
        forward(function, own, always=short)
        left = {part[3][1] for statement in statements(function.body) for value in values(statement)
                + ([statement.place] if type(statement) is tree.Set else []) for part in v.walk(value)
                if part[0] == "leaf" and part[3][0] == "local"} & own
        called = {}
        for old in sorted(left, key=lambda name: int(name.split()[-1])):
            new = base = self.name_for(function, old)
            count = 2
            while new in function.locals or new in called.values():
                new, count = f"{base}_{count}", count + 1
            called[old] = new
        for old, new in called.items():
            function.locals[new] = function.locals[old]
        for statement in statements(function.body):
            from .webs import rename_local
            change_values(statement, lambda value: rename_local(value, called))
            if type(statement) is tree.Set and statement.place[3][0] == "local" and statement.place[3][1] in called:
                statement.place = statement.place[:3] + (("local", called[statement.place[3][1]]),) + statement.place[4:]
        for name in list(function.locals):
            if name in own or name in KINDS:
                del function.locals[name]

    def name_for(self, function, old):
        """What a register's variable that stays is called: as the field or the variable it was read from"""
        for statement in statements(function.body):
            if type(statement) is tree.Set and statement.place[3] == ("local", old):
                value = statement.value
                while value[0] in ("trunc", "zext", "sext"):
                    value = value[2]
                if value[0] == "leaf":
                    key = value[3]
                    if key[0] == "field":
                        return key[2]
                    if key[0] == "element":
                        return key[1].lower().removesuffix("_16").removesuffix("_32")
                    if key[0] == "local" and key[1] not in function.locals.keys() & self.own:
                        return key[1] + "_factor" if old.startswith(("chip factor",)) else key[1] + "_" + CALLED[old.rsplit(" ", 1)[0]]
        return CALLED[old.rsplit(" ", 1)[0]]


def said(value):
    """The dividend's halves as one number, and a division as C has it where that is the same"""
    if value[0] != "leaf" or value[3][0] != "made":
        return None
    kids = [v.replace(kid, said) for kid in value[4]]
    if value[3][1] == "join":
        return v.join(*kids)
    dividend, divisor = kids
    if value[3][1] in ("divide", "remainder_of") and divisor[0] == "c" and divisor[2]:
        low, high = v.span(dividend)
        by = divisor[2] - 0x10000 if divisor[2] >> 15 else divisor[2]
        if max(abs(low), abs(high)) // abs(by) <= 0x7FFF:
            made = v.make("quo" if value[3][1] == "divide" else "rem", dividend, v.number(by, 32))
            return v.trunc(made, 16)
    if value[3][1] == "divide_long" and divisor[0] == "c" and divisor[2]:
        return v.make("uquo", dividend, divisor)
    return v.with_kids(value, kids)


def short(value):
    """A value as short as a name: a variable, a number, a part of one"""
    if value[0] == "leaf" and value[3] == ("made", "join"):
        return all(short(kid) for kid in value[4])
    while value[0] in ("trunc", "zext", "sext") or value[0] in ("shr", "neg") and value[2][0] == "leaf":
        value = value[2]
    return value[0] == "c" or value[0] == "leaf" and value[3][0] in ("local", "number", "global")


class ChipFlow(Flow):
    """The ways through a function, where a call reads the registers the called one finds, and may write the ones it does"""

    def __init__(self, function, chips):
        self.chips = chips
        super().__init__(function)

    def reads(self, point):
        found = super().reads(point)
        for part in self.calls(point):
            found |= self.chips.finds.get(part[3][1], set())
        return found

    def writes(self, point):
        found = super().writes(point)
        for part in self.calls(point):
            found |= self.chips.leaves.get(part[3][1], set())
        return found
