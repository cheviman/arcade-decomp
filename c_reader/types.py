"""
Name:        types.py
Description: C's types for a computer and its compiler (Model): their sizes, where each field of a structure is, which are
             the same, what arithmetic makes of two, and what a value of one may be
Version:     0.1.0
Created:     31-12-2026
Modified:    31-12-2026
Author:      Sebastian Toyos
"""
CONST, VOLATILE, RESTRICT = 1, 2, 4
# name: (rank, signed)
INTS = {"_Bool": (0, False), "char": (1, True), "signed char": (1, True), "unsigned char": (1, False),
        "short": (2, True), "unsigned short": (2, False), "int": (3, True), "unsigned int": (3, False),
        "long": (4, True), "unsigned long": (4, False), "long long": (5, True), "unsigned long long": (5, False)}
FLOATS = {"float": (6, 4), "double": (7, 8), "long double": (8, 16)}
UNSIGNED = {name: ("unsigned " + name) for name in ("int", "long", "long long", "short")}


class T:
    """k: void, one of INTS or FLOATS, enum, ptr, array, func, struct (a union too: its tag says), bad (already reported)"""
    __slots__ = ("k", "to", "n", "params", "more", "tag", "q", "noreturn")

    def __init__(self, k, to=None, n=None, params=None, more=False, tag=None, q=0, noreturn=False):
        self.k, self.to, self.n, self.params, self.more, self.tag, self.q = k, to, n, params, more, tag, q
        self.noreturn = noreturn

    def become(self, other):
        for name in T.__slots__:
            setattr(self, name, getattr(other, name))

    def __str__(self):
        return show(self)


class Tag:
    """A structure's, a union's or an enumeration's name and what it is made of"""
    __slots__ = ("kind", "name", "fields", "by_name", "size", "align", "low", "high", "names", "where", "outer")

    def __init__(self, kind, name, where, outer):
        self.kind, self.name, self.where, self.outer = kind, name, where, outer
        self.fields, self.by_name, self.size, self.align = None, None, None, 1
        self.low, self.high, self.names = 0, 0, None


class Field:
    __slots__ = ("name", "type", "at", "bits")

    def __init__(self, name, type, at, bits=None):
        self.name, self.type, self.at, self.bits = name, type, at, bits


BASE = {name: T(name) for name in ("void", "bad", *INTS, *FLOATS)}
INT, UINT, VOID, BAD, CHAR = BASE["int"], BASE["unsigned int"], BASE["void"], BASE["bad"], BASE["char"]
QUALIFIED = {}


def ptr(to, q=0):
    return T("ptr", to, q=q)


def qualified(t, q):
    """The type with these qualifiers too; an array's are its elements'"""
    if t.q | q == t.q:
        return t
    if t.k == "array":
        return T("array", qualified(t.to, q), t.n)
    if t.k in INTS or t.k in FLOATS or t.k == "void":
        key = t.k, t.q | q
        if key not in QUALIFIED:
            QUALIFIED[key] = T(t.k, q=t.q | q)
        return QUALIFIED[key]
    return T(t.k, t.to, t.n, t.params, t.more, t.tag, t.q | q, t.noreturn)


def bare(t):
    """The type with no qualifiers of its own"""
    if not t.q:
        return t
    return BASE[t.k] if t.k in BASE else T(t.k, t.to, t.n, t.params, t.more, t.tag, 0, t.noreturn)


def show(t, inner=""):
    said = "".join(w for b, w in ((CONST, "const "), (VOLATILE, "volatile ")) if t.q & b)
    if t.k == "ptr":
        mine = "*" + said + inner
        return show(t.to, f"({mine})" if t.to.k in ("array", "func") else mine)
    if t.k == "array":
        return show(t.to, f"{inner}[{'' if t.n is None else t.n}]")
    if t.k == "func":
        given = "" if t.params is None else ", ".join(show(p) for p, _ in t.params) or "void"
        return show(t.to, f"{inner}({given}{', ...' if t.more else ''})")
    name = f"{t.tag.kind} {t.tag.name or '(no name)'}" if t.k in ("struct", "enum") else t.k
    return said + name + (" " + inner if inner else "")


def is_int(t):
    return t.k in INTS or t.k == "enum"


def is_number(t):
    return t.k in INTS or t.k in FLOATS or t.k == "enum"


def is_scalar(t):
    return is_number(t) or t.k == "ptr"


class Model:
    """The computer the C is built for, as its compiler has it"""

    def __init__(self, name, long, pointer, big=False, msvc=False):
        self.name, self.long, self.pointer, self.big, self.msvc = name, long, pointer, big, msvc
        self.sizes = {"_Bool": 1, "char": 1, "signed char": 1, "unsigned char": 1, "short": 2, "unsigned short": 2, "int": 4,
                      "unsigned int": 4, "long": long, "unsigned long": long, "long long": 8, "unsigned long long": 8,
                      "float": 4, "double": 8, "long double": 8 if msvc else 16, "void": 1, "func": 1, "ptr": pointer,
                      "enum": 4}
        self.word = "int" if pointer == 4 else "long" if long == 8 else "long long"
        self.size_t = BASE[UNSIGNED[self.word]]
        self.ptrdiff_t = BASE[self.word]

    def defines(self):
        said = {"__SIZE_TYPE__": UNSIGNED[self.word], "__INTPTR_TYPE__": self.word, "__UINTPTR_TYPE__": UNSIGNED[self.word],
                "__STDC_VERSION__": "201112L", "__STDC__": "1"}
        if self.long == 8:
            said["C_READER_LONG_64"] = "1"
        if self.msvc:
            said.update({"_MSC_VER": "1940", "_WIN32": "1"})
            if self.pointer == 8:
                said["_WIN64"] = "1"
        else:
            said.update({"__GNUC__": "14", "__ORDER_LITTLE_ENDIAN__": "1234", "__ORDER_BIG_ENDIAN__": "4321",
                         "__BYTE_ORDER__": "4321" if self.big else "1234"})
        return said

    # ---- sizes ----

    def size(self, t):
        """The bytes of a type, or None if it is not known"""
        if t.k == "array":
            one = self.size(t.to)
            return None if t.n is None or one is None else one * t.n
        if t.k == "struct":
            return t.tag.size
        return self.sizes.get(t.k)

    def align(self, t):
        if t.k == "array":
            return self.align(t.to)
        if t.k == "struct":
            return t.tag.align
        return self.sizes.get(t.k, 1)

    def lay_out(self, tag, members, pack):
        """Where each member is: members are [(name, type, bits or None, its own _Alignas)]"""
        at, most, end, held = 0, 1, 0, []
        bit_at = None                       # (the unit's place, its size, the bits taken)
        for name, t, bits, own in members:
            size, align = self.size(t) or 0, self.align(t)
            align = max(min(align, pack) if pack else align, own or 1)
            if bits is not None:
                if bit_at and bit_at[1] == size and bit_at[2] + bits <= size * 8 and bits:
                    bit_at = bit_at[0], size, bit_at[2] + bits
                    held.append(Field(name, t, bit_at[0], bits))
                    continue
                bit_at = None
                if not bits:
                    continue
            else:
                bit_at = None
            place = 0 if tag.kind == "union" else (at + align - 1) // align * align
            if bits is not None:
                bit_at = place, size, bits
            held.append(Field(name, t, place, bits))
            at, most, end = place + size, max(most, align), max(end, place + size)
        tag.fields, tag.align = held, most
        tag.size = (end + most - 1) // most * most
        tag.by_name = {}
        for field in held:
            if field.name:
                tag.by_name[field.name] = field
            elif field.type.k == "struct" and field.type.tag.by_name:
                for name, inner in field.type.tag.by_name.items():
                    tag.by_name[name] = Field(name, inner.type, field.at + inner.at, inner.bits)

    # ---- numbers ----

    def enum_as(self, t):
        """The integer an enumeration's objects are: GCC's have no sign if no name of it is below 0, MSVC's are ints"""
        return INT if self.msvc or t.tag.low < 0 else UINT

    def bits(self, t):
        return self.sizes[t.k] * 8

    def signed(self, t):
        return INTS[self.enum_as(t).k if t.k == "enum" else t.k][1]

    def range(self, t):
        if t.k == "_Bool":
            return 0, 1
        bits = self.bits(t)
        return (-(1 << bits - 1), (1 << bits - 1) - 1) if self.signed(t) else (0, (1 << bits) - 1)

    def wrap(self, value, t):
        if t.k == "_Bool":
            return int(value != 0)
        bits = self.bits(t)
        value &= (1 << bits) - 1
        return value - (1 << bits) if self.signed(t) and value >> bits - 1 else value

    def promoted(self, t):
        if t.k == "enum":
            return self.enum_as(t)
        return INT if INTS.get(t.k, (9,))[0] < 3 else bare(t)

    def usual(self, one, two):
        """What two numbers are together"""
        for name in ("long double", "double", "float"):
            if name in (one.k, two.k):
                return BASE[name]
        one, two = self.promoted(one), self.promoted(two)
        if one.k == two.k:
            return one
        (rank1, sign1), (rank2, sign2) = INTS[one.k], INTS[two.k]
        if sign1 == sign2:
            return one if rank1 > rank2 else two
        plain, signed = (two, one) if sign1 else (one, two)
        if INTS[plain.k][0] >= INTS[signed.k][0]:
            return plain
        return signed if self.sizes[signed.k] > self.sizes[plain.k] else BASE[UNSIGNED[signed.k]]

    # ---- the same type ----

    def compatible(self, one, two, qualifiers=True):
        if one is two or "bad" in (one.k, two.k):
            return True
        if qualifiers and (one.q ^ two.q) & (CONST | VOLATILE):
            return False
        if one.k != two.k:
            if "enum" in (one.k, two.k):
                other, enum = (one, two) if two.k == "enum" else (two, one)
                return other.k == self.enum_as(enum).k
            return False
        if one.k == "ptr":
            return self.compatible(one.to, two.to)
        if one.k == "array":
            return (one.n is None or two.n is None or one.n == two.n) and self.compatible(one.to, two.to)
        if one.k in ("struct", "enum"):
            mine, other = one.tag, two.tag
            if mine is other:
                return True
            if mine.name is None or other.name is None:     # (one of a header, read again in another file)
                return mine.name is other.name and mine.where.line == other.where.line and mine.where.file is other.where.file
            return (mine.name, mine.kind, mine.outer) == (other.name, other.kind, other.outer)
        if one.k == "func":
            if not self.compatible(one.to, two.to):
                return False
            if one.params is None or two.params is None:
                return True
            return one.more == two.more and len(one.params) == len(two.params) and all(
                self.compatible(a, b, False) for (a, _), (b, _) in zip(one.params, two.params))
        return True
