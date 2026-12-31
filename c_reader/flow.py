"""
Name:        flow.py
Description: what a function read by c11.py does with its variables and how it ends, as a compiler follows it: one read
             before it is given a value, a way out with no value, a case that goes on into the next, code nothing gets to,
             what nothing reads, and a variable changed and used at once
Version:     0.1.0
Created:     31-12-2026
Modified:    31-12-2026
Author:      Sebastian Toyos
"""
from .c11 import FALLS
from .types import show

# what glibc's headers say not to pass by (with -O2 -D_FORTIFY_SOURCE)
RESULTS = {"fread", "fgets", "realloc", "system", "fscanf", "scanf", "malloc", "calloc"}


def merged(one, two):
    """Two ways that come together; None: nothing gets there. A state is (what may have no value yet, what surely has none)"""
    if one is None or two is None:
        return two if one is None else one
    return one[0] | two[0], one[1] & two[1]


class Flow:
    def __init__(self, function, say):
        self.function, self.out = function, say
        self.gotos, self.talks = {}, False
        self.read, self.taken, self.given = set(), set(), set()
        self.said = set()
        self.breaks, self.continues, self.switches = [], [], []

    def say(self, kind, tok, what):
        if self.talks and (kind, tok.line, what) not in self.said:
            self.said.add((kind, tok.line, what))
            self.out(kind, tok, what)

    def run(self):
        function = self.function
        for self.talks in (False, True):
            start = frozenset(), frozenset()
            end = self.does(function.body, start)
        self.talks = True
        t = function.sym.type
        if end is not None:
            if t.noreturn:
                self.say("noreturn-returns", function.end, f"{function.sym.name} says it does not come back, and does")
            elif t.to.k != "void" and function.sym.name != "main":
                self.say("return-type", function.end, f"{function.sym.name} can end with no return of a {show(t.to)}")
        for sym in function.locals:
            if sym.kind != "var" or sym.storage == "extern":
                continue
            if sym.type.k in ("array", "struct") and not sym.init and not sym.static and sym in self.read and \
                    sym not in self.taken | self.given:
                self.say("uninit", sym.tok, f"{sym.name} is read and never given a value")
            if not sym.used:
                self.say("unused-variable", sym.tok, f"{sym.name} is not used")
            elif sym not in self.read and sym not in self.taken and not sym.static:
                self.say("unused-but-set", sym.tok, f"{sym.name} is given values nothing reads")
        for sym in function.params:
            if not sym.used:
                self.say("unused-parameter", sym.tok, f"the parameter {sym.name} of {function.sym.name} is not used")
            elif sym not in self.read and sym not in self.taken:
                self.say("unused-but-set-parameter", sym.tok, f"the parameter {sym.name} is given values nothing reads")
        if function.deepest > 120:
            self.say("msvc-nesting", function.name, f"{function.deepest} blocks and else ifs one inside another: MSVC takes 128")

    # ---- expressions ----

    def uses(self, sym, tok, state):
        self.read.add(sym)
        if state is not None and sym in state[0]:
            sure = sym in state[1]
            self.say("uninit" if sure else "maybe-uninit", tok,
                     f"{sym.name} is read {'before it has a value' if sure else 'where one way there gives it no value'}")
            return state[0] - {sym}, state[1] - {sym}
        return state

    def sets(self, sym, state):
        self.given.add(sym)
        if state is not None and sym in state[0]:
            return state[0] - {sym}, state[1] - {sym}
        return state

    def holder(self, n):
        """The variable a place is a part of, with no pointer in between; None: none is"""
        while True:
            if n.op == "var":
                return n.x
            if n.op == "member":
                n = n.a[0]
            elif n.op == "index" and n.a[0].op == "decay":
                n = n.a[0].a[0]
            else:
                return None

    def place(self, n, state):
        """What working a place out reads, without reading what is there"""
        if n.op == "var":
            return state
        if n.op == "member":
            return self.place(n.a[0], state)
        if n.op == "index":
            inner = n.a[0]
            state = self.place(inner.a[0], state) if inner.op == "decay" else self.value(inner, state)
            return self.value(n.a[1], state)
        if n.op == "deref":
            return self.value(n.a[0], state)
        return self.value(n, state)

    def value(self, n, state):
        """The state after an expression"""
        op = n.op
        if op in ("num", "str", "sizeof", "bad"):
            for part in n.a:
                state = self.value(part, state)
            return state
        if op == "var":
            return self.uses(n.x, n.tok, state) if n.x.kind == "var" else state
        if op == "unreachable":
            return None
        if op in ("member", "index", "deref"):
            state = self.place(n, state)
            sym = self.holder(n)
            return self.uses(sym, n.tok, state) if sym is not None else state
        if op in ("addr", "decay"):
            state = self.place(n.a[0], state)
            sym = self.holder(n.a[0])
            if sym is not None:
                self.taken.add(sym)
                state = self.sets(sym, state)
            return state
        if op == "assign":
            to = n.a[0]
            sym = self.holder(to)
            state = self.place(to, state)
            if n.x != "=" and sym is not None:
                held = self.read.copy() if sym not in self.read else None
                state = self.uses(sym, n.tok, state)
                if held is not None and to.op == "var":
                    self.read = held
            state = self.value(n.a[1], state)
            return self.sets(sym, state) if sym is not None else state
        if op == "step":
            sym = self.holder(n.a[0])
            state = self.place(n.a[0], state)
            return self.uses(sym, n.tok, state) if sym is not None else state
        if op in ("logic", "not", "cond"):
            if op == "cond":
                yes, no = self.test(n.a[0], state)
                return merged(self.value(n.a[1], yes), self.value(n.a[2], no))
            return merged(*self.test(n, state))
        if op == "call":
            for part in n.a:
                state = self.value(part, state)
            called = n.a[0].t.to if n.a[0].t.k == "ptr" else None
            return None if called is not None and called.noreturn else state
        for part in n.a:
            state = self.value(part, state)
        return state

    def test(self, n, state):
        """(the state if it is true, the state if it is not)"""
        if n.op == "not":
            return self.test(n.a[0], state)[::-1]
        if n.op == "logic":
            yes, no = self.test(n.a[0], state)
            if n.x == "&&":
                yes, no2 = self.test(n.a[1], yes)
            else:
                yes2, no = self.test(n.a[1], no)
                return merged(yes, yes2), no
            return yes, merged(no, no2)
        state = self.value(n, state)
        if n.val is not None:
            return (state, None) if n.val else (None, state)
        return state, state

    # ---- a variable changed and used with nothing that says which comes first ----

    def changed(self, n):
        """(the variables an expression changes, those it reads), as far as no order is said"""
        op = n.op
        if op == "var":
            return set(), {n.x}
        if op in ("logic", "comma"):
            return self.changed(n.a[0])
        if op == "cond":
            self.changed(n.a[1])
            self.changed(n.a[2])
            return self.changed(n.a[0])
        if op == "decay":
            return set(), set()
        parts = [self.changed(p) for p in n.a]
        if op == "assign":
            sym = n.a[0].x if n.a[0].op == "var" else None
            if sym is not None:
                if sym in parts[1][0]:
                    self.say("sequence", n.tok, f"{sym.name} is changed twice at once")
                return parts[1][0] | {sym}, parts[1][1]
        elif op == "step" and n.a[0].op == "var":
            return {n.a[0].x}, set()
        for at, (writes, _) in enumerate(parts):
            for other, (writes2, reads2) in enumerate(parts):
                if at != other:
                    for sym in writes & (writes2 | reads2):
                        self.say("sequence", n.tok, f"{sym.name} is changed and used at once")
        if op == "call":
            return set(), set().union(*(r for _, r in parts)) if parts else set()
        return set().union(*(w for w, _ in parts)) if parts else set(), set().union(*(r for _, r in parts)) if parts else set()

    def whole(self, n, state):
        if self.talks:
            self.changed(n)
        return self.value(n, state)

    # ---- statements ----

    def does(self, s, state):
        op, a = s.op, s.a
        if op == "block":
            before = None
            for part in a:
                if state is None and part.op not in ("case", "label", "decl", "empty") and (before is None or before.op not in (
                        "case", "label")):
                    if not (part.op == "break" or part.op == "expr" and part.a.op == "unreachable"):
                        self.say("unreachable", part.tok, "code nothing gets to")
                if part.op == "case" and state is not None and before is not None and self.switches:
                    self.goes_on(before, part)
                state = self.does(part, state)
                before = part
            return state
        if op == "expr":
            if a.op == "call" and a.x in RESULTS:
                self.say("unused-result", s.tok, f"nothing looks at what {a.x} gives back")
            return self.whole(a, state)
        if op == "decl":
            sym, value = a
            if sym.kind != "var" or sym.static or sym.storage == "extern":
                return state
            if value is not None:
                return self.whole(value, state)
            if sym.type.k in ("array", "struct"):
                return state                # (as a whole: said at the end)
            return None if state is None else (state[0] | {sym}, state[1] | {sym})
        if op == "empty":
            return state
        if op == "if":
            if self.talks:
                self.changed(a[0])
            yes, no = self.test(a[0], state)
            yes = self.does(a[1], yes)
            if a[2] is not None:
                no = self.does(a[2], no)
            return merged(yes, no)
        if op in ("while", "do", "for"):
            return self.loops(op, a, state)
        if op == "switch":
            state = self.whole(a[0], state)
            self.breaks.append(None)
            self.switches.append(state)
            end = self.does(a[1], None)
            self.switches.pop()
            end = merged(end, self.breaks.pop())
            return end if "default" in a[2] else merged(end, state)
        if op == "case":
            return self.does(a, merged(state, self.switches[-1]))
        if op == "label":
            name, inner = a
            return self.does(inner, merged(state, self.gotos.get(name)))
        if op == "goto":
            self.gotos[a] = merged(self.gotos.get(a), state)
            return None
        if op == "break":
            if self.breaks:
                self.breaks[-1] = merged(self.breaks[-1], state)
            return None
        if op == "continue":
            if self.continues:
                self.continues[-1] = merged(self.continues[-1], state)
            return None
        if op == "return":
            if a is not None:
                self.whole(a, state)
            return None
        raise ValueError(op)

    def loops(self, op, a, state):
        step = None
        if op == "for":
            first, test, step, body = a
            for part in first:
                state = self.does(part, state)
        else:
            test, body = a
        self.breaks.append(None)
        self.continues.append(None)
        if op == "do":
            state = merged(self.does(body, state), self.continues.pop())
            _, no = self.test(test, state)
        else:
            yes, no = self.test(test, state) if test is not None else (state, None)
            if test is not None and self.talks:
                self.changed(test)
            end = merged(self.does(body, yes), self.continues.pop())
            if step is not None:
                end = self.whole(step, end)
            if test is not None:
                no = merged(no, self.quietly(test, end)[1])
        return merged(no, self.breaks.pop())

    def quietly(self, test, state):
        talks, self.talks = self.talks, False
        found = self.test(test, state)
        self.talks = talks
        return found

    def goes_on(self, before, part):
        inner = before
        while inner.op == "case":
            inner = inner.a
        if inner.op == "empty" and before.op == "case":
            return
        after = part
        while after.op == "case":
            after = after.a
        if after.op == "break":
            return
        source = part.tok.file
        lines = range(before.tok.line, part.tok.line + 1)
        if not any(FALLS.search(source.comments.get(line, "")) for line in lines):
            self.say("fallthrough", part.tok, "the case before goes on into this one, and nothing says it means to")
