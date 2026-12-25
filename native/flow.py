"""
Name:        flow.py
Description: the ways through a function: what each point reads and writes, what reaches it and what is read after it
Version:     0.1.0
Created:     24-12-2026
Modified:    24-12-2026
Author:      Sebastian Toyos
"""
from . import tree, value as v


class Point:
    """A step of the function: a statement with no others in it, or the test of one that has. 'kind' says which"""
    __slots__ = ("statement", "kind", "next", "before", "index")

    def __init__(self, statement, kind):
        self.statement, self.kind = statement, kind
        self.next, self.before, self.index = [], [], 0


class Flow:
    def __init__(self, function):
        self.function = function
        self.points = []
        self.breaks, self.continues = [], []
        self.start = self.point(None, "start")
        self.end = Point(None, "end")
        for last in self.body(function.body, [self.start]):
            self.link(last, self.end)
        self.end.index = len(self.points)
        self.points.append(self.end)

    def point(self, statement, kind):
        made = Point(statement, kind)
        made.index = len(self.points)
        self.points.append(made)
        return made

    @staticmethod
    def link(a, b):
        if b not in a.next:
            a.next.append(b)
            b.before.append(a)

    def step(self, statement, kind, come):
        made = self.point(statement, kind)
        for one in come:
            self.link(one, made)
        return made

    def body(self, body, come):
        """Goes through 'body' from the points in 'come': the ones it is left from"""
        for statement in body:
            come = self.one(statement, come)
        return come

    def one(self, statement, come):
        kind = type(statement)
        if kind in (tree.Set, tree.Do):
            made = self.step(statement, "do", come)
            if any(self.never_back(part) for part in v.walk(statement.value)):
                return []
            return [made]
        if kind is tree.If:
            test = self.step(statement, "test", come)
            left = self.body(statement.yes, [test])
            return left + (self.body(statement.no, [test]) if statement.no is not None else [test])
        if kind is tree.While:
            test = self.step(statement, "test", come)
            self.breaks.append([])
            self.continues.append([])
            for last in self.body(statement.body, [test]) + self.continues.pop():
                self.link(last, test)
            return [test] + self.breaks.pop()
        if kind is tree.DoWhile:
            top = self.step(None, "top", come)
            self.breaks.append([])
            self.continues.append([])
            left = self.body(statement.body, [top]) + self.continues.pop()
            broke = self.breaks.pop()
            test = self.step(statement, "test", left)
            self.link(test, top)
            return [test] + broke
        if kind is tree.Forever:
            top = self.step(None, "top", come)
            self.breaks.append([])
            self.continues.append([])
            for last in self.body(statement.body, [top]) + self.continues.pop():
                self.link(last, top)
            return self.breaks.pop()
        if kind is tree.For:
            come = self.one(statement.start, come)
            test = self.step(statement, "test", come)
            self.breaks.append([])
            self.continues.append([])
            left = self.body(statement.body, [test]) + self.continues.pop()
            for last in self.one(statement.step, left):
                self.link(last, test)
            return [test] + self.breaks.pop()
        if kind is tree.Switch:
            test = self.step(statement, "test", come)
            self.breaks.append([])
            left, default = [], False
            for cases, body in statement.cases:
                default |= None in cases
                left = self.body(body, [test] + left)
            return left + self.breaks.pop() + ([] if default else [test])
        if kind is tree.Return:
            made = self.step(statement, "do", come)
            if statement.value is None or not any(self.never_back(part) for part in v.walk(statement.value)):
                self.link(made, self.end)
            return []
        if kind is tree.Break:
            self.breaks[-1] += come
            return []
        if kind is tree.Continue:
            self.continues[-1] += come
            return []
        if kind is tree.Block:
            return self.body(statement.body, come)
        raise TypeError(statement)

    def never_back(self, value):
        return value[0] == "leaf" and value[3][0] == "call" and value[3][1] in self.function.program.no_return

    def there(self):
        """The points that a way from the start comes to"""
        found, work = {self.start.index}, [self.start]
        while work:
            for one in work.pop().next:
                if one.index not in found:
                    found.add(one.index)
                    work.append(one)
        return found

    # ---- what a point reads and writes ----

    def reads(self, point):
        """The names of the locals a point reads: "x", and "*p" of what a pointer to a result has"""
        found = set()
        statement = point.statement
        if statement is None:
            return found
        whole = []
        if point.kind == "test":
            whole = [statement.value if type(statement) is tree.Switch else statement.test]
        elif type(statement) is tree.Set:
            whole = [statement.value, *statement.place[4]]
        elif getattr(statement, "value", None) is not None:
            whole = [statement.value]
        for value in whole:
            for part in v.walk(value):
                if part[0] == "leaf":
                    self.leaf_reads(part, found)
        return found

    def leaf_reads(self, part, found):
        key = part[3]
        if key[0] == "local":
            found.add(key[1])
        elif key[0] == "deref":
            found.add("*" + key[1])
        elif key[0] == "call" and key[1] in self.function.program.functions:
            called = self.function.program.functions[key[1]]
            for (kind, name), kid in zip(called.params, part[4]):
                if kind.stars and kid[0] == "leaf" and name in self.function.program.reads_first(called):
                    found.add(("" if kid[3][0] == "ref" else "*") + kid[3][1])

    def writes(self, point):
        found = set()
        statement = point.statement
        if statement is None:
            return found
        if point.kind == "do" and type(statement) is tree.Set:
            key = statement.place[3]
            if key[0] == "local":
                found.add(key[1])
            elif key[0] == "deref":
                found.add("*" + key[1])
        for part in self.calls(point):
            called = self.function.program.functions.get(part[3][1])
            for (kind, name), kid in zip(called.params if called else (), part[4]):
                if kind.stars and kid[0] == "leaf":
                    found.add(("" if kid[3][0] == "ref" else "*") + kid[3][1])
        return found

    def kept(self, point):
        """What a call at the point may write and may leave as it was"""
        found = set()
        for part in self.calls(point):
            called = self.function.program.functions.get(part[3][1])
            for (kind, name), kid in zip(called.params if called else (), part[4]):
                if kind.stars and kid[0] == "leaf" and name in self.function.program.keeps(called):
                    found.add(("" if kid[3][0] == "ref" else "*") + kid[3][1])
        return found

    def kills(self, point):
        """What the point surely writes"""
        return self.writes(point) - self.kept(point)

    def calls(self, point):
        statement = point.statement
        if statement is None:
            return
        if point.kind == "test":
            whole = [statement.value if type(statement) is tree.Switch else statement.test]
        elif type(statement) is tree.Set:
            whole = [statement.value, *statement.place[4]]
        else:
            whole = [statement.value] if getattr(statement, "value", None) is not None else []
        for value in whole:
            for part in v.walk(value):
                if part[0] == "leaf" and part[3][0] == "call":
                    yield part

    def read_unset(self):
        """The locals that may be read before anything sets them"""
        params = {name for _, name in self.function.params}
        return {name for name in self.live_at_start() if name not in params and not name.startswith("*")}

    def live_at_start(self):
        """What the function reads of what it finds: its parameters, and the variables nothing has set"""
        reads = [self.reads(point) for point in self.points]
        writes = [self.kills(point) for point in self.points]
        live = [set() for _ in self.points]
        work = list(self.points)
        while work:
            point = work.pop()
            after = set().union(*(live[one.index] for one in point.next)) if point.next else set()
            new = reads[point.index] | (after - writes[point.index])
            if new != live[point.index]:
                live[point.index] = new
                work += point.before
        return live[self.start.index]

    def reach_the_end(self, names):
        """Which of 'names' a way from the start to the end does not write"""
        kills = [self.kills(point) & names for point in self.points]
        there = [set() for _ in self.points]
        work = [(self.start, set(names))]
        while work:
            point, left = work.pop()
            left = left - there[point.index]
            if not left:
                continue
            there[point.index] |= left
            left = left - kills[point.index]
            work += [(one, left) for one in point.next]
        return there[self.end.index]
