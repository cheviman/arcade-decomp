# license:BSD-3-Clause
# copyright-holders:Sebastian Toyos
"""
Name:        pair_accesses.py
Description: the Z80's two 8-bit accesses of one 16-bit place through a register pair, as a single 16-bit access
Version:     0.2.0
Created:     06-12-2026
Modified:    06-12-2026
Author:      Sebastian Toyos

The Z80 reads and writes a 16-bit value of memory a byte at a time through a register pair (BC, DE or HL):
"ld a,($E784); ld l,a; ld a,($E785); ld h,a", "ld l,(ix+2); ld h,(ix+3)", "ld a,l; ld ($E784),a; ld a,h;
ld ($E785),a", "ld (ix+2),l; ld (ix+3),h". Where the place is one the caller names (a 16-bit variable or field), the
two accesses become one 16-bit access of the pair, in the same block (no code runs between them). The C reads and
writes such a place once, as the 16-bit value it is (sound->engine_sweep_position, player->position), where the Z80
does it a byte at a time with nothing between. memory.STATE_PAIR_ACCESSES (game_profile's SOUND_PAIR_ACCESSES: the
places' names) turns it on. The IR is little-endian, so ir.Load(address, 16) is the byte at address plus 256 times
the byte at address + 1, the low byte first, as the pair holds it.

The addresses are compared by their place (key), as the block computes them: a constant, IX or IY plus a constant, a
page's register whose low byte the block set ("ld l,$02", then "inc l" or "inc hl"), a register plus a constant
("inc de"). A copy of two bytes ("ld a,(de); ld (hl),a; inc de; inc l; ld a,(de); ld (hl),a") becomes one 16-bit
load stored once, the C's player->position = z80_read16(header).
"""
from decompiler import memory
from v60 import ir

PAIRS = (0, 1, 2)
INDEXED = (3, 4)


def temp_of(statement):
    """The ir.Temp an ir.SetTemp writes to, or None for any other statement."""
    if not isinstance(statement, ir.SetTemp):
        return None
    for name in ("temp", "name"):
        if hasattr(statement, name):
            return getattr(statement, name)
    return None


def byte_of(statements, at, node):
    """Which byte of which pair the 8-bit value 'node' read by statements[at] is: (P, 0) for Op("trunc",
    (Reg(P, 16),), 8), (P, 1) for Op("trunc", (Op("shr", (Reg(P, 16), Const(8, 8)), 16),), 8), with P in (0, 1, 2);
    for Reg(6, 8): the value of the last ir.SetReg with index 6 before 'at' in statements, resolved the same way, and
    only if no ir.SetReg of that P lies between it and 'at'; else None."""
    if isinstance(node, ir.Op) and node.name == "trunc" and node.bits == 8 and len(node.args) == 1:
        inner = node.args[0]
        if isinstance(inner, ir.Reg) and inner.index in PAIRS and inner.bits == 16:
            return (inner.index, 0)
        if isinstance(inner, ir.Op) and inner.name == "shr" and inner.bits == 16 and len(inner.args) == 2 \
                and isinstance(inner.args[0], ir.Reg) and inner.args[0].index in PAIRS \
                and isinstance(inner.args[1], ir.Const) and inner.args[1].value == 8:
            return (inner.args[0].index, 1)
        return None
    if isinstance(node, ir.Reg) and node.index == 6 and node.bits == 8:
        for i in range(at - 1, -1, -1):
            statement = statements[i]
            if isinstance(statement, ir.SetReg) and statement.index == 6:
                found = byte_of(statements, i, statement.value)
                if found is None:
                    return None
                for k in range(i + 1, at):
                    between = statements[k]
                    if isinstance(between, ir.SetReg) and between.index == found[0]:
                        return None
                return found
        return None
    return None


def loaded_from(statements, at, node):
    """The address X of the 8-bit memory read the value 'node' (read by statements[at]) is: for an ir.Temp, the value
    of the last ir.SetTemp of that temp before 'at' if it is ir.Load(X, 8); for Reg(6, 8), the last ir.SetReg with
    index 6 before 'at', whose value must be such a temp (resolved the same way); else None."""
    if isinstance(node, ir.Temp):
        for i in range(at - 1, -1, -1):
            written = temp_of(statements[i])
            if written is not None and written == node:
                value = statements[i].value
                if isinstance(value, ir.Load) and value.bits == 8:
                    return value.address
                return None
        return None
    if isinstance(node, ir.Reg) and node.index == 6 and node.bits == 8:
        for i in range(at - 1, -1, -1):
            statement = statements[i]
            if isinstance(statement, ir.SetReg) and statement.index == 6:
                return loaded_from(statements, i, statement.value)
        return None
    return None


def low_source(value, pair):
    """The V of the lifter's low-byte form of a pair's register, Op("or", (Op("and", (Reg(P, 16),
    Const(0xFF00, 16)), 16), Op("zext", (V,), 16)), 16), or None for any other value."""
    if not (isinstance(value, ir.Op) and value.name == "or" and value.bits == 16 and len(value.args) == 2):
        return None
    mask, zext = value.args
    if not (isinstance(mask, ir.Op) and mask.name == "and" and mask.bits == 16 and len(mask.args) == 2
            and isinstance(mask.args[0], ir.Reg) and mask.args[0].index == pair
            and isinstance(mask.args[1], ir.Const) and mask.args[1].value == 0xFF00):
        return None
    if not (isinstance(zext, ir.Op) and zext.name == "zext" and zext.bits == 16 and len(zext.args) == 1):
        return None
    return zext.args[0]


def high_source(value, pair):
    """The W of the lifter's high-byte form of a pair's register, Op("or", (Op("and", (Reg(P, 16),
    Const(0x00FF, 16)), 16), Op("shl", (Op("zext", (W,), 16), Const(8, 8)), 16)), 16), or None for any other value."""
    if not (isinstance(value, ir.Op) and value.name == "or" and value.bits == 16 and len(value.args) == 2):
        return None
    mask, shift = value.args
    if not (isinstance(mask, ir.Op) and mask.name == "and" and mask.bits == 16 and len(mask.args) == 2
            and isinstance(mask.args[0], ir.Reg) and mask.args[0].index == pair
            and isinstance(mask.args[1], ir.Const) and mask.args[1].value == 0x00FF):
        return None
    if not (isinstance(shift, ir.Op) and shift.name == "shl" and shift.bits == 16 and len(shift.args) == 2
            and isinstance(shift.args[1], ir.Const) and shift.args[1].value == 8):
        return None
    zext = shift.args[0]
    if not (isinstance(zext, ir.Op) and zext.name == "zext" and zext.bits == 16 and len(zext.args) == 1):
        return None
    return zext.args[0]


def last_set(statements, at, register):
    """The index of the last ir.SetReg of 'register' before 'at', or -1."""
    for i in range(at - 1, -1, -1):
        statement = statements[i]
        if isinstance(statement, ir.SetReg) and statement.index == register:
            return i
    return -1


def temp_value(statements, at, node):
    """(value, index) of the last ir.SetTemp of the ir.Temp 'node' before 'at'; for any other node, (node, at)."""
    if isinstance(node, ir.Temp):
        for i in range(at - 1, -1, -1):
            written = temp_of(statements[i])
            if written is not None and written == node:
                return statements[i].value, i
    return node, at


def page_set(statements, at, pair):
    """The index of the last ir.SetReg of 'pair' before 'at' whose value is NOT of the form Op("or",
    (Op("and", (Reg(pair, 16), Const(0xFF00, 16)), 16), X), 16) (any X: it keeps the high byte), or -1."""
    for i in range(at - 1, -1, -1):
        statement = statements[i]
        if not (isinstance(statement, ir.SetReg) and statement.index == pair):
            continue
        value = statement.value
        if isinstance(value, ir.Op) and value.name == "or" and value.bits == 16 and len(value.args) == 2 \
                and isinstance(value.args[0], ir.Op) and value.args[0].name == "and" \
                and value.args[0].bits == 16 and len(value.args[0].args) == 2 \
                and isinstance(value.args[0].args[0], ir.Reg) and value.args[0].args[0].index == pair \
                and isinstance(value.args[0].args[1], ir.Const) and value.args[0].args[1].value == 0xFF00:
            continue
        return i
    return -1


def resolve(statements, at, pair):
    """The key of the pair 'pair' as statements[at] reads it: (("reg", pair, -1), 0) when the block never set it; else,
    by the last ir.SetReg of 'pair' before 'at' (m), the "ld l,k" form's (("page", pair, page_set), k), the "inc l"
    form's previous key with its offset one more (None when there is no page or the low byte was 0xFF), the
    Op("add", (Reg(pair, 16), Const(c, 16)), 16)'s previous key with c added to its offset (None past a page's 0xFF,
    else the offset modulo 0x10000), or (("reg", pair, m), 0)."""
    m = last_set(statements, at, pair)
    if m == -1:
        return (("reg", pair, -1), 0)
    value = statements[m].value
    if isinstance(value, ir.Op) and value.name == "or" and value.bits == 16 and len(value.args) == 2 \
            and isinstance(value.args[0], ir.Op) and value.args[0].name == "and" \
            and value.args[0].bits == 16 and len(value.args[0].args) == 2 \
            and isinstance(value.args[0].args[0], ir.Reg) and value.args[0].args[0].index == pair \
            and isinstance(value.args[1], ir.Const) and value.args[1].bits == 16:
        return (("page", pair, page_set(statements, m, pair)), value.args[1].value)
    low = low_source(value, pair)
    incremented = False
    if low is not None:
        inner, s = temp_value(statements, m, low)
        if isinstance(inner, ir.Op) and inner.name == "add" and inner.bits == 8 and len(inner.args) == 2 \
                and isinstance(inner.args[1], ir.Const) and inner.args[1].value == 1:
            base, _ = temp_value(statements, s, inner.args[0])
            incremented = isinstance(base, ir.Op) and base.name == "trunc" and base.bits == 8 \
                    and len(base.args) == 1 and isinstance(base.args[0], ir.Reg) \
                    and base.args[0].index == pair and base.args[0].bits == 16
    if incremented:
        previous = resolve(statements, m, pair)
        if previous is None or previous[0][0] != "page" or previous[1] == 0xFF:
            return None
        return (previous[0], previous[1] + 1)
    if isinstance(value, ir.Op) and value.name == "add" and value.bits == 16 and len(value.args) == 2 \
            and isinstance(value.args[0], ir.Reg) and value.args[0].index == pair \
            and isinstance(value.args[1], ir.Const) and value.args[1].bits == 16:
        shift = value.args[1].value
        previous = resolve(statements, m, pair)
        if previous is None:
            return None
        base, offset = previous
        if base[0] == "page":
            return (base, offset + shift) if offset + shift <= 0xFF else None
        return (base, (offset + shift) & 0xFFFF)
    return (("reg", pair, m), 0)


def key(statements, at, address):
    """The place of the address node 'address' as statements[at] reads it, a tuple (base, offset), or None:
    (("const",), n) for Const(n, 16); (("index", R, last_set), d) for Op("add", (Reg(R, 16), Const(d, 16)), 16) with
    R in INDEXED; resolve(statements, at, P) for Reg(P, 16) with P in PAIRS; None for any other node."""
    if isinstance(address, ir.Const) and address.bits == 16:
        return (("const",), address.value)
    if isinstance(address, ir.Op) and address.name == "add" and address.bits == 16 \
            and len(address.args) == 2 and isinstance(address.args[0], ir.Reg) \
            and address.args[0].index in INDEXED and isinstance(address.args[1], ir.Const):
        index = address.args[0].index
        return (("index", index, last_set(statements, at, index)), address.args[1].value)
    if isinstance(address, ir.Reg) and address.bits == 16 and address.index in PAIRS:
        return resolve(statements, at, address.index)
    return None


def following(place):
    """The key of the byte after 'place': None for None; None for a "page" base at 0xFF; else (base, offset + 1 &
    0xFFFF)."""
    if place is None:
        return None
    base, offset = place
    if base[0] == "page" and offset == 0xFF:
        return None
    return (base, (offset + 1) & 0xFFFF)


def copied_from(statements, at, node):
    """(address, index) of the 8-bit memory read the copy form's value 'node' (read by statements[at]) is: for
    Reg(6, 8), the value of the last ir.SetReg of 6 before 'at' (None if none); then, for that value or for 'node'
    itself an ir.Temp, temp_value gives (ir.Load(X, 8), s) -> (X, s); else None."""
    if isinstance(node, ir.Reg) and node.index == 6 and node.bits == 8:
        i = last_set(statements, at, 6)
        if i == -1:
            return None
        node = statements[i].value
    if isinstance(node, ir.Temp):
        value, s = temp_value(statements, at, node)
        if isinstance(value, ir.Load) and value.bits == 8:
            return value.address, s
    return None


def free_between(statements, i, j, pair, reads_pair=False):
    """True for the statements strictly between i and j of a join: an ir.SetReg, an ir.SetTemp or an ir.SetFlag, none
    of them a Store, an Effect or a Call, no ir.SetReg of 'pair' when 'pair' is given, and no Reg of 'pair' read when
    'reads_pair' (the pair holds half a value there)."""
    for k in range(i + 1, j):
        between = statements[k]
        if not isinstance(between, (ir.SetReg, ir.SetTemp, ir.SetFlag)):
            return False
        if pair is not None and isinstance(between, ir.SetReg) and between.index == pair:
            return False
        if reads_pair:
            for expression in ir.statement_expressions(between):
                for node in ir.walk(expression):
                    if isinstance(node, ir.Reg) and node.index == pair:
                        return False
    return True


def reads_place(statements, i, j, place):
    """True when a statement strictly between i and j reads the byte at 'place' (an ir.Load whose address has that
    key there): joined, the store at i would have written it already."""
    for k in range(i + 1, j):
        for expression in ir.statement_expressions(statements[k]):
            for node in ir.walk(expression):
                if isinstance(node, ir.Load) and key(statements, k, node.address) == place:
                    return True
    return False


def drop_step(statements, i, end, place):
    """After a join of two stores through a page's register (the key 'place' at i, the second store was at 'end'):
    the one step of the register between them (inc l, inc hl), which only moved it to the second byte, is dropped
    where the register's next write keeps only its high byte (ld l,$07) and nothing reads it before: else it points
    into the middle of the 16-bit place. The step's flags stay. Returns True when it dropped one."""
    base, _ = place
    if base[0] != "page":
        return False
    register = base[1]
    steps = [k for k in range(i + 1, end) if isinstance(statements[k], ir.SetReg) and statements[k].index == register]
    if len(steps) != 1:
        return False
    value = statements[steps[0]].value
    if low_source(value, register) is None and not (
            isinstance(value, ir.Op) and value.name == "add" and isinstance(value.args[0], ir.Reg)
            and value.args[0].index == register and value.args[1] == ir.Const(1, 16)):
        return False

    def reads(node):
        return any(isinstance(inner, ir.Reg) and inner.index == register for inner in ir.walk(node))

    for k in range(steps[0] + 1, len(statements)):
        statement = statements[k]
        if isinstance(statement, ir.SetReg) and statement.index == register:
            kept = statement.value
            if isinstance(kept, ir.Op) and kept.name == "or" and len(kept.args) == 2 \
                    and kept.args[0] == ir.Op("and", (ir.Reg(register, 16), ir.Const(0xFF00, 16)), 16) \
                    and not reads(kept.args[1]):
                del statements[steps[0]]
                return True
            return False
        if any(reads(expression) for expression in ir.statement_expressions(statement)):
            return False
    return False


def join_block(statements, place):
    """Rewrites one block's list of statements in place; 'place(key)' is True for a key whose 16-bit place may be
    joined. Returns the list of the keys it joined, in order."""
    joined = []
    i = 0
    while i < len(statements):
        statement = statements[i]
        if isinstance(statement, ir.Store) and statement.bits == 8:
            k = key(statements, i, statement.address)
            if k is not None and place(k):
                after = following(k)
                j = -1
                for t in range(i + 1, len(statements)):
                    if isinstance(statements[t], ir.Store):
                        j = t
                        break
                other = statements[j] if j != -1 else None
                if other is not None and after is not None and other.bits == 8 \
                        and key(statements, j, other.address) == after and free_between(statements, i, j, None) \
                        and not reads_place(statements, i, j, after):
                    low = byte_of(statements, i, statement.value)
                    high = byte_of(statements, j, other.value)
                    if low is not None and low[1] == 0 and high == (low[0], 1) \
                            and not any(isinstance(between, ir.SetReg) and between.index == low[0]
                                        for between in statements[i + 1:j]):
                        statements[i] = ir.Store(statement.address, ir.Reg(low[0], 16), 16)
                        del statements[j]
                        joined.append(k)
                        drop_step(statements, i, j, k)
                    else:
                        first = copied_from(statements, i, statement.value)
                        second = copied_from(statements, j, other.value)
                        if first is not None and second is not None:
                            x, s = first
                            y, s2 = second
                            moved = key(statements, s2, y)
                            if moved is not None and moved == following(key(statements, s, x)) \
                                    and key(statements, i, x) == key(statements, s, x):
                                statements[i] = ir.Store(statement.address, ir.Load(x, 16), 16)
                                del statements[j]
                                joined.append(k)
                                drop_step(statements, i, j, k)
        elif isinstance(statement, ir.SetReg) and statement.index in PAIRS:
            pair = statement.index
            source = low_source(statement.value, pair)
            x = loaded_from(statements, i, source) if source is not None else None
            found = copied_from(statements, i, source) if source is not None else None
            if x is not None and found is not None and found[0] == x \
                    and not any(isinstance(node, ir.Reg) and node.index == pair for node in ir.walk(x)):
                s = found[1]
                k = key(statements, s, x)
                if k is not None and place(k) and key(statements, i, x) == k:
                    j = -1
                    for t in range(i + 1, len(statements)):
                        if isinstance(statements[t], ir.SetReg) and statements[t].index == pair:
                            j = t
                            break
                    high = high_source(statements[j].value, pair) if j != -1 else None
                    y = loaded_from(statements, j, high) if high is not None else None
                    second = copied_from(statements, j, high) if high is not None else None
                    if y is not None and second is not None and second[0] == y:
                        moved = key(statements, second[1], y)
                        if moved is not None and moved == following(k) \
                                and free_between(statements, i, j, pair, True):
                            statements[i] = ir.SetReg(pair, ir.Load(x, 16))
                            del statements[j]
                            joined.append(k)
        i += 1
    return joined


def join(built, place):
    """join_block over every block's statements of every function of 'built' (a dict entry -> function,
    function.blocks a dict label -> block). Returns all the keys joined, one list."""
    joined = []
    for function in built.values():
        for block in function.blocks.values():
            joined.extend(join_block(block.statements, place))
    return joined


def places(names):
    """memory.STATE_PAIR_ACCESSES's places as {name: (address or offset, indexed)}: a variable's name, or a field's as
    STRUCT.FIELD, each 16 bits wide in the symbols (names: disassemble.Names), else SystemExit."""
    variables = {name: (address, kind) for address, (name, kind) in names.variables.items()}
    fields = {f"{struct}.{name}": (offset, kind) for (struct, offset), (name, kind) in names.fields.items()}
    found = {}
    for name in sorted(memory.STATE_PAIR_ACCESSES):
        held = variables.get(name) or fields.get(name)
        if held is None:
            raise SystemExit(f"STATE_PAIR_ACCESSES: {name} is no variable or field of the symbols")
        if held[1] not in ("u16", "s16"):
            raise SystemExit(f"STATE_PAIR_ACCESSES: {name} is {held[1]}, not a 16-bit place")
        found[name] = (held[0], name in fields)
    return found


def apply(built, names):
    """The joins of memory.STATE_PAIR_ACCESSES's places over the blocks of 'built' (none without it); the guard: a
    place none of whose accesses joins, else SystemExit. Returns the keys joined, {entry: keys}."""
    if not memory.STATE_PAIR_ACCESSES:
        return {}
    found = places(names)
    constants = {address for address, indexed in found.values() if not indexed}
    offsets = {address for address, indexed in found.values() if indexed}

    def place(k):
        if k is None:
            return False
        base, offset = k
        if base[0] == "const":
            return offset in constants
        return base[0] in ("index", "page") and offset in offsets

    joined = {entry: join({entry: function}, place) for entry, function in built.items()}
    for name, (address, indexed) in found.items():
        hit = False
        for base, offset in (each for keys in joined.values() for each in keys):
            if not indexed:
                hit = hit or (base == ("const",) and offset == address)
            else:
                hit = hit or (base[0] in ("index", "page") and offset == address)
        if not hit:
            raise SystemExit(f"STATE_PAIR_ACCESSES: {name}: no two byte accesses of it to join")
    return joined


def page_pairs(joined):
    """The (entry, pair) of every function's pair a joined access reached a page's record through (apply's result,
    {entry: keys}): a pointer to the record, which z80/pairs.py keeps whole (it would split a pair the function now
    uses a byte at a time more often than whole, its second store and step gone)."""
    return sorted({(entry, base[1]) for entry, keys in joined.items() for base, _ in keys if base[0] == "page"})
