"""
Name:        zero_facts.py
Description: the registers and temporaries known to be 0 where a statement runs, on every way to it, from the
             branches' conditions (cell_bytes.py, memory.CELL_CHARACTER_BYTES)
Version:     0.1.0
Created:     17-12-2026
Modified:    17-12-2026
Author:      Sebastian Toyos

(step 9, t9f) print_hex_digits clears the cells before its digits with the number it has shifted down: the loop of
the digits ends when its count runs out or the number's higher digits are 0, and the clearing runs only while the
count has not, so the number is 0 there. The facts at a point: the variables known 0, those known not 0, clauses
(at least one of these is 0: the false way of "a != 0 && b != 0") and aliases (a register copied from a temporary,
while neither is written again). A write forgets what was known of what it writes (a call or an effect, of every
register); a branch's condition, true one way and false the other, adds what it says (==/!= 0 of a variable, the
and of two, the or of two that is false); a clause whose other variables are known not 0 says the one left is 0.
Where ways meet, what all of them know. A sketch the local worker drafted from a written spec and a check, reviewed.
"""

from v60 import ir

_ZERO_OPS = ("trunc", "fits", "zext")
_UNSAT = object()


class Facts:
    """Immutable point facts: zero, nonzero, clauses, aliases."""

    __slots__ = ("zero", "nonzero", "clauses", "aliases")

    def __init__(self, zero=(), nonzero=(), clauses=(), aliases=()):
        self.zero = frozenset(zero)
        self.nonzero = frozenset(nonzero)
        self.clauses = frozenset(clauses)
        self.aliases = frozenset(aliases)

    def known_zero(self, variable):
        if variable in self.zero:
            return True
        for a, b in self.aliases:
            if (a == variable and b in self.zero) or (b == variable and a in self.zero):
                return True
        return False

    def __eq__(self, other):
        return (isinstance(other, Facts) and self.zero == other.zero
                and self.nonzero == other.nonzero
                and self.clauses == other.clauses
                and self.aliases == other.aliases)

    def __hash__(self):
        return hash((self.zero, self.nonzero, self.clauses, self.aliases))

    def __repr__(self):
        return "Facts(%r, %r, %r, %r)" % (self.zero, self.nonzero, self.clauses, self.aliases)


def _meet(a, b):
    return Facts(a.zero & b.zero, a.nonzero & b.nonzero,
                 a.clauses & b.clauses, a.aliases & b.aliases)


def _var_of(node):
    if isinstance(node, ir.Reg):
        return ("r", node.index)
    if isinstance(node, ir.Temp):
        return ("t", node.name)
    return None


def _is_zero_const(node):
    return isinstance(node, ir.Const) and node.value == 0


def _forget(facts, x):
    return Facts(facts.zero - {x}, facts.nonzero - {x},
                 frozenset(c for c in facts.clauses if x not in c),
                 frozenset(p for p in facts.aliases if x not in p))


def _write(facts, x, v):
    facts = _forget(facts, x)
    if isinstance(v, ir.Const):
        if v.value == 0:
            return Facts(facts.zero | {x}, facts.nonzero, facts.clauses, facts.aliases)
        return facts
    y = _var_of(v)
    if y is None:
        return facts
    aliases = facts.aliases | {(x, y), (y, x)}
    zero, nonzero = facts.zero, facts.nonzero
    if y in facts.zero:
        zero = zero | {x}
    if y in facts.nonzero:
        nonzero = nonzero | {x}
    return Facts(zero, nonzero, facts.clauses, aliases)


def _forget_registers(facts):
    return Facts(frozenset(v for v in facts.zero if v[0] != "r"),
                 frozenset(v for v in facts.nonzero if v[0] != "r"),
                 frozenset(c for c in facts.clauses if not any(v[0] == "r" for v in c)),
                 frozenset(p for p in facts.aliases if p[0][0] != "r" and p[1][0] != "r"))


def _apply_statement(facts, stmt):
    if isinstance(stmt, ir.SetReg):
        return _write(facts, ("r", stmt.index), stmt.value)
    if isinstance(stmt, ir.SetTemp):
        return _write(facts, ("t", stmt.temp.name), stmt.value)
    if isinstance(stmt, (ir.Call, ir.Effect)):
        return _forget_registers(facts)
    return facts


def _effect(cond, pol):
    """List of additions, _UNSAT, or None (refines nothing)."""
    if not isinstance(cond, ir.Op):
        return None
    name, args = cond.name, cond.args
    if name in ("ne", "eq") and len(args) == 2 and _is_zero_const(args[1]):
        v = _var_of(args[0])
        if v is None:
            return None
        zero = (name == "eq") == pol
        return [("zero" if zero else "nonzero", v)]
    if name in ("and", "or") and getattr(cond, "bits", None) == 1 and len(args) == 2:
        a, b = args
        if name == "and" and not pol:
            ea, eb = _effect(a, False), _effect(b, False)
            if ea is _UNSAT or eb is _UNSAT:
                return _UNSAT
            if (ea is not None and len(ea) == 1 and ea[0][0] == "zero"
                    and eb is not None and len(eb) == 1 and eb[0][0] == "zero"):
                return [("clause", frozenset((ea[0][1], eb[0][1])))]
            return None
        if name == "or" and pol:
            return None
        ea, eb = _effect(a, pol), _effect(b, pol)
        if ea is _UNSAT or eb is _UNSAT:
            return _UNSAT
        out = []
        if ea is not None:
            out.extend(ea)
        if eb is not None:
            out.extend(eb)
        return out or None
    return None


def _resolve(zero, nonzero, clauses, aliases):
    zero, nonzero, clauses = set(zero), set(nonzero), set(clauses)
    changed = True
    while changed:
        changed = False
        for a, b in aliases:
            for x, y in ((a, b), (b, a)):
                if y in zero and x not in zero:
                    zero.add(x)
                    changed = True
                if y in nonzero and x not in nonzero:
                    nonzero.add(x)
                    changed = True
        kept = set()
        for c in clauses:
            c2 = frozenset(v for v in c if v not in nonzero)
            if c2 != c:
                changed = True
            if not c2:
                return None
            if any(v in zero for v in c2):
                changed = True
                continue
            if len(c2) == 1:
                (v,) = c2
                if v not in zero:
                    zero.add(v)
                    changed = True
                continue
            kept.add(c2)
        clauses = kept
    return zero, nonzero, frozenset(clauses)


def _refine(facts, cond, pol):
    eff = _effect(cond, pol)
    if eff is _UNSAT:
        return None
    if not eff:
        return facts
    zero, nonzero, clauses, aliases = set(facts.zero), set(facts.nonzero), set(facts.clauses), set(facts.aliases)
    for kind, val in eff:
        if kind == "zero":
            zero.add(val)
        elif kind == "nonzero":
            nonzero.add(val)
        else:
            clauses.add(val)
    res = _resolve(zero, nonzero, clauses, aliases)
    if res is None:
        return None
    return Facts(res[0], res[1], res[2], aliases)


def _successors(end, facts):
    if isinstance(end, ir.Branch):
        out = []
        t = _refine(facts, end.condition, True)
        if t is not None:
            out.append((end.target, t))
        f = _refine(facts, end.condition, False)
        if f is not None:
            out.append((end.otherwise, f))
        return out
    if isinstance(end, ir.Goto):
        return [(end.target, facts)]
    return []


def facts_before(function):
    cached = getattr(function, "_zero_facts", None)
    if cached is not None:
        return cached
    blocks = function.blocks
    result = {}
    facts = {function.entry: Facts()}
    worklist = [function.entry]
    while worklist:
        label = worklist.pop()
        block = blocks.get(label)
        if block is None:
            continue
        current = facts[label]
        for stmt in block.statements:
            result[id(stmt)] = current
            current = _apply_statement(current, stmt)
        end = block.end
        result[id(end)] = current
        for succ, refined in _successors(end, current):
            if succ not in facts:
                facts[succ] = refined
                worklist.append(succ)
            else:
                new = _meet(facts[succ], refined)
                if new != facts[succ]:
                    facts[succ] = new
                    worklist.append(succ)
    try:
        function._zero_facts = result
    except AttributeError:
        pass
    return result


def is_zero(function, statement, node):
    while (isinstance(node, ir.Op) and node.name in _ZERO_OPS
           and len(node.args) == 1):
        node = node.args[0]
    var = _var_of(node)
    if var is None:
        return False
    facts = facts_before(function).get(id(statement))
    return facts is not None and facts.known_zero(var)
