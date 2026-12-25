"""
Name:        loops.py
Description: the loops that count down to less than zero, as loops that count
Version:     0.1.0
Created:     24-12-2026
Modified:    24-12-2026
Author:      Sebastian Toyos

The 68000 repeats with DBRA: a register with the times less one, taken down after each, until it goes below zero. Here that
is for (count = 0; count < 4; count++), or down to zero where the loop looks at the count. Each web of a variable has to
have its own name still (webs.own_names).
"""
from . import tree, value as v
from .program import inner_blocks, statements, values

HALF = 0x8000


def count_up(program):
    """Gives how many loops it said again"""
    return sum(Loops(function).run() for function in program.functions.values())


class Loops:
    def __init__(self, function):
        self.function, self.count = function, 0

    def run(self):
        self.params = {name for _, name in self.function.params}
        self.block(self.function.body)
        return self.count

    # ---- the count's places ----

    def uses(self, body, name):
        """(how many times it is read, how many it is set) in a body"""
        reads = sets = 0
        for statement in statements(body):
            for value in values(statement):
                reads += sum(1 for part in v.walk(value) if part[0] == "leaf" and part[3] in (("local", name), ("ref", name)))
            if type(statement) is tree.Set and statement.place[3] == ("local", name):
                sets += 1
        return reads, sets

    @staticmethod
    def counted(test):
        """The variable of 'count != 0xFFFF', or None"""
        if test[0] == "ne" and test[3] == ("c", 16, 0xFFFF) and test[2][0] == "leaf" and test[2][3][0] == "local":
            return test[2]
        return None

    def body_of(self, loop, count):
        """(the body without the step, whether it looks at the count), or None if it does something else with it"""
        name = count[3][1]
        step = [index for index, one in enumerate(loop.body) if type(one) is tree.Set and one.place[3] == ("local", name)]
        if len(step) != 1 or loop.body[step[0]].value != v.make("add", loop.body[step[0]].place, v.number(-1, 16)):
            return None
        before, after = loop.body[:step[0]], loop.body[step[0] + 1:]
        if self.uses(after, name) != (0, 0) or self.uses(before, name)[1] or self.goes_on(loop.body):
            return None
        return before + after, bool(self.uses(before, name)[0])

    def goes_on(self, body):
        """Whether a 'continue' of the loop is in the body"""
        for statement in body:
            if type(statement) is tree.Continue:
                return True
            if type(statement) in (tree.While, tree.DoWhile, tree.Forever, tree.For):
                continue
            if any(self.goes_on(block) for block in inner_blocks(statement)):
                return True
        return False

    def block(self, body):
        for statement in body:
            for inner in inner_blocks(statement):
                self.block(inner)
        index = 0
        while index < len(body):
            statement = body[index]
            loop = statement
            guarded = False
            if type(statement) is tree.If and not statement.no and len(statement.yes) == 1:
                loop, guarded = statement.yes[0], True
            count = self.counted(loop.test) if type(loop) is tree.DoWhile else None
            made = None
            if count is not None and count[3][1] not in self.params:
                made = self.guarded(body, index, statement, loop, count) if guarded else self.constant(body, index, loop, count)
            if made is not None:
                index = made
                self.count += 1
            index += 1

    def start_of(self, body, index, name):
        """Where in the block the count is set for the loop at 'index': the last thing done with it, or None"""
        for at in range(index - 1, -1, -1):
            one = body[at]
            if type(one) is tree.Set and one.place[3] == ("local", name):
                return at
            if self.uses([one], name) != (0, 0):
                return None
        return None

    def constant(self, body, index, loop, count):
        name = count[3][1]
        at = self.start_of(body, index, name)
        if at is None or body[at].value[0] != "c" or body[at].value[2] >= HALF - 1:
            return None
        times, found = body[at].value[2], self.body_of(loop, count)
        if found is None:
            return None
        inside, looked = found
        reads, sets = self.uses(self.function.body, name)
        own_reads, own_sets = self.uses([loop], name)
        if reads != own_reads or sets != own_sets + 1:
            return None
        zero = v.number(0, 16)
        if looked:
            new = tree.For(tree.Set("=", count, v.number(times, 16)), v.make("sle", zero, count),
                           tree.Set("=", count, v.make("add", count, v.number(-1, 16))), inside)
        else:
            new = tree.For(tree.Set("=", count, zero), v.make("ult", count, v.number(times + 1, 16)),
                           tree.Set("=", count, v.make("add", count, v.number(1, 16))), inside)
        body[index] = new
        del body[at]
        return index - 1

    def guarded(self, body, index, statement, loop, count):
        """if (count >= 0) do ... while (count != -1)"""
        name = count[3][1]
        if statement.test != v.make("sle", v.number(0, 16), count):
            return None
        found = self.body_of(loop, count)
        if found is None:
            return None
        inside, _ = found
        down = tree.Set("=", count, v.make("add", count, v.number(-1, 16)))
        reads, sets = self.uses(self.function.body, name)
        own_reads, own_sets = self.uses([statement], name)
        at = self.start_of(body, index, name)
        if reads != own_reads and not (at is not None and self.uses([body[at]], name)[0]):
            # (looked at elsewhere: it has to be left as it was)
            if self.read_after(body, index, name):
                return None
        if at is None:
            body[index] = tree.While(statement.test, inside + [down])
            return index
        start = body.pop(at)
        body[index - 1] = tree.For(start, statement.test, down, inside)
        return index - 1

    def read_after(self, body, index, name):
        return True
