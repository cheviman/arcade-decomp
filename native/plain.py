"""
Name:        plain.py
Description: the last touches on the C as it is said: what the processor needed several steps for, in one
Version:     0.1.0
Created:     25-12-2026
Modified:    25-12-2026
Author:      Sebastian Toyos

It works on a function's C once its variables are the memory's (stage.write_placed), and only says again what is exactly the
same:

    value = (a << 8) | b | 0x8000; a = value >> 8; b = value;      a |= 0x80;
    before = n; n = before - 1; if (before == 1)                   n--; if (n == 0)
    (x & 1) != 0 || (x & 0x80) != 0                                (x & 0x81) != 0
    ((x << 8) & 0x8000) != 0                                       (x & 0x80) != 0
    (int16_t)((int16_t)(a << 8) | b)                               (int16_t)((a << 8) | b)
    x = x;                                                         nothing
"""
from . import tree
from .tree import Binary, Call, Cast, Choice, Declare, Do, DoWhile, For, Forever, If, Index, Member, Name, Num, Set, Step, Switch, Type, Unary, While

INTEGERS = {"uint8_t": (8, False), "int8_t": (8, True), "uint16_t": (16, False), "int16_t": (16, True), "uint32_t": (32, False), "int32_t": (32, True)}


def walk(value):
    yield value
    for part in parts(value):
        yield from walk(part)


def parts(value):
    if isinstance(value, Call):
        return list(value.args)
    if isinstance(value, Member):
        return [value.base]
    if isinstance(value, Index):
        return [value.base, value.index]
    if isinstance(value, (Unary, Step, Cast)):
        return [value.value]
    if isinstance(value, Binary):
        return [value.left, value.right]
    if isinstance(value, Choice):
        return [value.test, value.yes, value.no]
    return []


def rebuilt(value, change):
    """The expression with 'change' done to each of its parts, the inner ones first"""
    if isinstance(value, Call):
        value = Call(value.name, [rebuilt(one, change) for one in value.args])
    elif isinstance(value, Member):
        value = Member(rebuilt(value.base, change), value.field, value.arrow)
    elif isinstance(value, Index):
        value = Index(rebuilt(value.base, change), rebuilt(value.index, change))
    elif isinstance(value, Unary):
        value = Unary(value.op, rebuilt(value.value, change))
    elif isinstance(value, Step):
        value = Step(value.op, rebuilt(value.value, change))
    elif isinstance(value, Cast):
        value = Cast(value.type, rebuilt(value.value, change))
    elif isinstance(value, Binary):
        value = Binary(value.op, rebuilt(value.left, change), rebuilt(value.right, change))
    elif isinstance(value, Choice):
        value = Choice(rebuilt(value.test, change), rebuilt(value.yes, change), rebuilt(value.no, change))
    return change(value)


def pure(value):
    return not any(isinstance(one, (Call, Step)) for one in walk(value))


def number(value):
    return Num(value, str(value) if value < 10 else f"0x{value:X}")


def blocks(statement):
    """The bodies a statement has in it"""
    if isinstance(statement, If):
        return [statement.yes] + ([statement.no] if statement.no is not None else [])
    if isinstance(statement, (While, DoWhile, Forever, For, tree.Block)):
        return [statement.body]
    if isinstance(statement, Switch):
        return [body for _, body in statement.cases]
    return []


def own_values(statement):
    """The expressions that are the statement's own, not of the bodies in it"""
    if isinstance(statement, Set):
        return [statement.place, statement.value]
    if isinstance(statement, Do):
        return [statement.value]
    if isinstance(statement, Declare):
        return [value for _, _, value in statement.names if value is not None]
    if isinstance(statement, (If, While, DoWhile)):
        return [statement.test]
    if isinstance(statement, For):
        return own_values(statement.start) + [statement.test] + own_values(statement.step)
    if isinstance(statement, Switch):
        return [statement.value]
    if isinstance(statement, tree.Return):
        return [statement.value] if statement.value is not None else []
    return []


def said(statement, name):
    """How many times a statement, with all there is in it, says a name"""
    count = sum(1 for value in own_values(statement) for one in walk(value) if one == Name(name))
    return count + sum(said(one, name) for body in blocks(statement) for one in body)


class Plain:
    def __init__(self, function, memory):
        self.function, self.memory, self.count = function, memory, 0
        self.types = {name: (kind.name.removeprefix("const "), kind.stars) for kind, name in function.params}
        self.params = set(self.types)
        for statement in function.body:
            if isinstance(statement, Declare):
                for stars, name, _ in statement.names:
                    self.types[name] = (str(statement.type).removeprefix("const "), stars)

    def run(self):
        for _ in range(3):
            before = self.count
            self.block(self.function.body)
            if self.count == before:
                break
        self.leave_unused()
        return self.count

    # ---- the types ----

    def cell(self, place):
        """What the memory's map says of a place: (type, count), or None"""
        if isinstance(place, Name):
            memory = self.memory.memories.get(place.name)
            if memory or place.name in self.types:
                return (("struct", memory.name), 0) if memory else None
            alone = [cell for one in self.memory.memories.values() for cell, _ in one.over if cell.name == place.name]
            return (alone[0].type, alone[0].count) if alone else None
        if isinstance(place, Index):
            found = self.cell(place.base)
            if found is None and isinstance(place.base, Name) and place.base.name in self.types:
                name, stars = self.types[place.base.name]
                return (("struct", name[7:]), 0) if stars == 1 and name.startswith("struct ") else None
            return (found[0], 0) if found and found[1] else None
        if isinstance(place, Member):
            record = None
            if place.arrow and isinstance(place.base, Name) and place.base.name in self.types:
                name, stars = self.types[place.base.name]
                record = name[7:] if stars == 1 and name.startswith("struct ") else None
            elif not place.arrow:
                found = self.cell(place.base)
                record = found[0][1] if found and not found[1] and found[0][0] == "struct" else None
            whole = self.memory.records.get(record) or self.memory.memories.get(record)
            for one in (whole.cells + [cell for cell, _ in whole.over]) if whole else ():
                if one.name == place.field:
                    return one.type, one.count
        return None

    def bits(self, place):
        """How many bits the number of a place or of a variable has, or None"""
        if isinstance(place, Name) and place.name in self.types:
            name, stars = self.types[place.name]
            return INTEGERS[name][0] if not stars and name in INTEGERS else None
        found = self.cell(place)
        return found[0][1] if found and not found[1] and found[0][0] == "int" else None

    # ---- the statements ----

    def block(self, body):
        for statement in body:
            for inner in blocks(statement):
                self.block(inner)
            self.values(statement)
        index = 0
        while index < len(body):
            if not (self.same(body, index) or self.joined(body, index) or self.counted(body, index) or self.either(body, index)):
                index += 1

    def values(self, statement):
        def change(value):
            new = self.value(value)
            self.count += new != value
            return new
        if isinstance(statement, Set):
            statement.place, statement.value = rebuilt(statement.place, change), rebuilt(statement.value, change)
        elif isinstance(statement, (Do, tree.Return, Switch)) and statement.value is not None:
            statement.value = rebuilt(statement.value, change)
        elif isinstance(statement, (If, While, DoWhile, For)):
            statement.test = rebuilt(statement.test, change)

    def same(self, body, index):
        """x = x"""
        one = body[index]
        if isinstance(one, Set) and one.op == "=" and one.place == one.value and pure(one.place):
            del body[index]
            self.count += 1
            return True
        return False

    def either(self, body, index):
        """An if with the same on both sides"""
        one = body[index]
        if isinstance(one, If) and one.no is not None and one.yes == one.no and pure(one.test):
            body[index:index + 1] = one.yes
            self.count += 1
            return True
        return False

    def counted(self, body, index):
        """before = n; n = before - 1; and a test of whether it was 1"""
        if index + 1 >= len(body):
            return False
        first, second = body[index], body[index + 1]
        if not (isinstance(first, Set) and isinstance(second, Set) and first.op == second.op == "=" and isinstance(first.place, Name)
                and first.place.name not in self.params and first.value == second.place and pure(second.place)
                and second.value == Binary("-", first.place, Num(1, "1")) and first.place != second.place):
            return False
        before, counter = first.place, second.place
        bits = self.bits(before)
        if bits is None or self.bits(counter) != bits:
            return False
        last = index + 2 == len(body)
        third = self.around(body) if last else body[index + 2]
        if not isinstance(third, (DoWhile,) if last else (If,)):
            return False
        if last and any(self.goes_on(statement) for statement in body):
            return False
        found = []

        def change(value):
            if isinstance(value, Binary) and value.op in ("==", "!=") and value.left == before and value.right == Num(1, "1"):
                found.append(value)
                return Binary(value.op, counter, Num(0, "0"))
            return value
        test = rebuilt(third.test, change)
        # (every time it is said: the three here, and the same in the other places it is used for this)
        here = 2 + len(found)
        if len(found) != 1 or not pure(third.test) or any(one == before for one in walk(test)) \
                or not self.only_here(body, index + 2 if last else index + 3, before.name, here):
            return False
        third.test = test
        body[index:index + 2] = [Do(Step("--", counter))]
        self.count += 1
        return True

    def goes_on(self, statement):
        """Whether a 'continue' of the loop it is in is there"""
        return isinstance(statement, tree.Continue) or not isinstance(statement, (While, DoWhile, Forever, For)) and any(
            self.goes_on(one) for body in blocks(statement) for one in body)

    def around(self, body):
        def find(outer):
            for statement in outer:
                for inner in blocks(statement):
                    if inner is body:
                        return statement
                    found = find(inner)
                    if found is not None:
                        return found
            return None
        return find(self.function.body)

    def only_here(self, body, after, name, here):
        """Whether what a variable gets at a place is not used but there: the statements before 'after' say it 'here' times"""
        total = sum(said(statement, name) for statement in self.function.body)
        if total == here:
            return True
        if type(body[after - 1]) is If and sum(said(one, name) for inner in blocks(body[after - 1]) for one in inner):
            return False
        for statement in body[after:]:
            if said(statement, name):
                if not (isinstance(statement, Set) and statement.op == "=" and statement.place == Name(name)
                        and not any(one == Name(name) for one in walk(statement.value))):
                    return False
                break
        return self.set_first(self.function.body, name)

    def set_first(self, body, name):
        """Whether in every block that says it, the first thing done with it is to set it (so nothing goes from one to another)"""
        fresh = False
        for statement in body:
            if not said(statement, name):
                continue
            inner = [one for one in blocks(statement) if any(said(part, name) for part in one)]
            own = [value for value in own_values(statement) if any(one == Name(name) for one in walk(value))]
            if isinstance(statement, Set) and statement.op == "=" and statement.place == Name(name) and not any(one == Name(name) for one in walk(statement.value)):
                fresh = True
                continue
            if isinstance(statement, DoWhile):
                if not self.set_first(statement.body, name) or not any(isinstance(one, Set) and one.place == Name(name) for one in statement.body):
                    return False
                continue
            if own and not fresh:
                return False
            if not fresh and not all(self.set_first(one, name) for one in inner):
                return False
            # (what it has after one that may set it is not what it had)
            fresh = fresh and not inner
        return True

    # ---- two values in one, only to copy them ----

    def joined(self, body, index):
        """value = several, one beside the other; and then each, on its own, to where it goes"""
        first = body[index]
        if not (isinstance(first, Set) and first.op == "=" and isinstance(first.place, Name) and first.place.name not in self.params):
            return False
        name, size = first.place.name, self.bits(first.place)
        if size not in (16, 32):
            return False
        bytes_ = self.bytes_of(first.value, size // 8)
        if bytes_ is None or len({one[0] for one in bytes_ if one[0] is not None}) < 2 and not any(one[0] is None for one in bytes_):
            return False
        at, new, written = index + 1, [], []
        while at < len(body):
            one = body[at]
            if not isinstance(one, Set):
                break
            if not said(one, name):
                # (something else in the middle of it)
                if any(said(later, name) for later in body[at + 1:at + 4]) and pure(one.place) and pure(one.value) and one.place != Name(name):
                    new.append(one)
                    written.append(one.place)
                    at += 1
                    continue
                break
            if one.place == Name(name):
                if one.op not in ("|=", "&=", "^=") or not isinstance(one.value, Num):
                    return False
                bytes_ = [self.masked(byte, one.op[0], one.value.value >> (8 * place) & 0xFF) for place, byte in enumerate(bytes_)]
                at += 1
                continue
            shift = 0
            value = one.value
            if isinstance(value, Binary) and value.op == ">>" and isinstance(value.right, Num):
                value, shift = value.left, value.right.value
            wide = self.bits(one.place)
            if one.op != "=" or value != Name(name) or shift % 8 or wide is None or shift + wide > size or not pure(one.place):
                return False
            goes = self.goes(one.place, bytes_[shift // 8:(shift + wide) // 8], written)
            if goes is None:
                return False
            new += goes
            written.append(one.place)
            at += 1
        if not any(said(one, name) for one in body[index + 1:at]):
            return False
        here = sum(said(statement, name) for statement in body[index:at])
        if not self.only_here(body, at, name, here):
            return False
        body[index:at] = new
        self.count += 1
        return True

    def masked(self, byte, op, mask):
        """A byte (where it is from, which one of that, and-mask, or-mask) with something more done to it"""
        source, which, keep, put = byte
        if op == "&":
            return source, which, keep & mask, put & mask
        if op == "|":
            return source, which, keep & ~mask & 0xFF, put | mask
        return None if mask else byte

    def bytes_of(self, value, count):
        """What each byte of a value is, the lowest first: (expression, which of its bytes, and-mask, or-mask); None: not known"""
        nothing = (None, 0, 0, 0)
        if isinstance(value, Num):
            return [(None, 0, 0, value.value >> (8 * place) & 0xFF) for place in range(count)]
        if isinstance(value, Cast) and value.type.stars == 0 and value.type.name in INTEGERS:
            bits, signed = INTEGERS[value.type.name]
            if signed and bits // 8 < count:
                return None
            inner = self.bytes_of(value.value, bits // 8)
            return None if inner is None else (inner + [nothing] * count)[:count]
        if isinstance(value, Binary) and value.op == "<<" and isinstance(value.right, Num) and value.right.value % 8 == 0:
            shift = value.right.value // 8
            inner = self.bytes_of(value.left, max(count - shift, 0))
            return None if inner is None else [nothing] * min(shift, count) + inner
        if isinstance(value, Binary) and value.op == "|":
            left, right = self.bytes_of(value.left, count), self.bytes_of(value.right, count)
            if left is None or right is None:
                return None
            out = []
            for one, other in zip(left, right):
                if one[0] is not None and other[0] is not None:
                    return None
                if one[0] is None:
                    one, other = other, one
                out.append(self.masked(one, "|", other[3]))
            return out
        if isinstance(value, Binary) and value.op == "&" and isinstance(value.right, Num):
            inner = self.bytes_of(value.left, count)
            if inner is not None and any(one[0] is not None for one in inner):
                return [self.masked(one, "&", value.right.value >> (8 * place) & 0xFF) for place, one in enumerate(inner)]
        if not pure(value):
            return None
        bits = self.bits(value)
        if bits is None and count > 2:
            return None         # (how far it goes, and its sign, are not known)
        if bits is not None and bits // 8 < count:
            kind = self.types[value.name][0] if isinstance(value, Name) else None
            found = None if kind else self.cell(value)
            if INTEGERS[kind][1] if kind else found[0][2]:
                return None
        have = count if bits is None else min(count, bits // 8)
        return [(value, place, 0xFF, 0) for place in range(have)] + [nothing] * (count - have)

    def goes(self, place, bytes_, written):
        """The statements that put those bytes in a place, or None"""
        if any(one is None for one in bytes_):
            return None
        source = next((one[0] for one in bytes_ if one[0] is not None), None)
        keep = sum(one[2] << (8 * at) for at, one in enumerate(bytes_))
        put = sum(one[3] << (8 * at) for at, one in enumerate(bytes_))
        if source is None or keep == 0:
            return [Set("=", place, number(put))]
        # (a byte that the masks clear can be of anything)
        if any((one[0] != source or one[1] != at) and one[2] for at, one in enumerate(bytes_)):
            return None
        if source != place and any(part in written for part in walk(source)):
            return None
        whole = (1 << (8 * len(bytes_))) - 1
        gone = whole & ~keep & ~put
        if source == place:
            return ([Set("&=", place, number(keep | put))] if gone else []) + ([Set("|=", place, number(put))] if put else [])
        value = source
        while isinstance(value, Cast) and value.type.stars == 0 and INTEGERS.get(value.type.name, (0,))[0] >= 8 * len(bytes_):
            value = value.value
        if gone:
            value = Binary("&", value, number(keep | put))
        return [Set("=", place, Binary("|", value, number(put)) if put else value)]

    # ---- the values ----

    def value(self, value):
        if isinstance(value, Binary):
            if value.op == "||":
                return self.either_bit(value)
            if value.op in ("==", "!=") and value.right == Num(0, "0") and isinstance(value.left, Binary) and value.left.op == "&":
                test = value.left
                if isinstance(test.right, Num) and isinstance(test.left, Binary) and test.left.op == "<<" and isinstance(test.left.right, Num):
                    shift, mask = test.left.right.value, test.right.value
                    if mask and mask < 0x80000000 and not mask & ((1 << shift) - 1):
                        return Binary(value.op, Binary("&", test.left.left, number(mask >> shift)), value.right)
            # the sign of the high byte
            if value.op in ("<", ">=") and value.right == Num(0, "0") and isinstance(value.left, Cast) and value.left.type == Type("int8_t", 0):
                inner = value.left.value
                if isinstance(inner, Binary) and inner.op == ">>" and inner.right == Num(8, "8"):
                    return Binary("!=" if value.op == "<" else "==", Binary("&", inner.left, Num(0x8000, "0x8000")), value.right)
        if isinstance(value, Cast) and value.type.stars == 0 and value.type.name in INTEGERS and isinstance(value.value, Binary) \
                and value.value.op in ("|", "&", "^", "+", "-"):
            bits, inner = INTEGERS[value.type.name][0], value.value

            def bare(one):
                kind = INTEGERS.get(one.type.name) if isinstance(one, Cast) and one.type.stars == 0 else None
                # (not of a sum: what is taken out of it could be past what an int has)
                return one.value if kind and kind[0] >= bits and inner.op in ("|", "&", "^") and kind[0] < 32 else one
            return Cast(value.type, Binary(inner.op, bare(inner.left), bare(inner.right)))
        if isinstance(value, Cast) and value.type.stars == 1 and isinstance(value.value, Name) and value.value.name in self.types \
                and self.types[value.value.name] == (value.type.name, 1):
            return value.value
        return value

    @staticmethod
    def bit_test(value):
        if isinstance(value, Binary) and value.op == "!=" and value.right == Num(0, "0") and isinstance(value.left, Binary) and value.left.op == "&" \
                and isinstance(value.left.right, Num) and pure(value.left.left):
            return value.left.left, value.left.right.value
        return None

    def either_bit(self, value):
        """Two tests of bits of the same, one after the other"""
        left = value.left.right if isinstance(value.left, Binary) and value.left.op == "||" else value.left
        one, other = self.bit_test(left), self.bit_test(value.right)
        if one is None or other is None or one[0] != other[0]:
            return value
        test = Binary("!=", Binary("&", one[0], number(one[1] | other[1])), Num(0, "0"))
        return test if left is value.left else Binary("||", value.left.left, test)

    def leave_unused(self):
        """Without the declarations of what is not said any more"""
        for statement in list(self.function.body):
            if isinstance(statement, Declare):
                statement.names = [one for one in statement.names if one[2] is not None or any(
                    said(other, one[1]) for other in self.function.body if other is not statement)]
                if not statement.names:
                    self.function.body.remove(statement)
