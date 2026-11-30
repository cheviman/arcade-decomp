"""
Name:        tested_calls.py
Description: finds the calls whose value is a flag that the next if tests and nothing else reads, for the C to
             write the call as the test, and the ones whose flag nothing reads, for it to write the call alone
Version:     0.1.0
Created:     29-11-2026
Modified:    29-11-2026
Author:      Sebastian Toyos

"carry = is_in_air(); if (carry == 0u)" is "if (!is_in_air())" when the value goes nowhere else (ENABLED), and
"carry = load_group();" is "load_group();" when nothing reads it (DROP_UNREAD). Both are off by default. They are
decided on the tree structure.py gives, which is what the C is written from (the blocks it was made of are joined
and copied on the way), for a call of one function that returns the flag. One whose flag nothing reads, on any way
on from it before it is set again, sets nothing. One is written as the test of an if when:
  - the call is the last statement before the if: only blocks with nothing in them between, and no label
  - the first thing the condition evaluates, whichever way it goes, is the flag alone (it, or its comparison
    with a constant): the first test of its || and &&, so the call is made exactly when it was, before the rest
    of the condition is worked out, and neither operator can skip it
  - the condition reads the flag nowhere else, and nothing reads it after the condition on any way on, before
    it is set again (the flag is a local variable, set once the call has come back: a call that does not come
    back, as one an interrupt or a longjmp leaves, sets it in neither form)
Anything the module does not follow (a goto or a label in the function, a block of the tree written in two
places, an effect the caller says may read the flag) leaves the C as it was. Every call that returns a flag is
counted once, as written into its if or with the reason it was not.
"""
from collections import Counter

from v60 import ir

from . import structure

ENABLED = False
DROP_UNREAD = False

UNREAD = "nothing reads it: the call alone"
WRITTEN = "tested by the if after it alone"    # (written into it with ENABLED)
NOT_TESTED = "no if tests it right after"
BETWEEN = "statements between the call and the if"
NOT_FIRST = "the condition evaluates something else first"
AGAIN = "the condition reads it again"
LATER = "read after the condition"
JUMPS = "a goto or a label in the function"
TWICE = "its block is in the tree twice"


def reads_flag(expression, flag):
    return any(isinstance(node, ir.Flag) and node.name == flag for node in ir.walk(expression))


def count_reads(expression, flag):
    return sum(isinstance(node, ir.Flag) and node.name == flag for node in ir.walk(expression))


def first_test(condition):
    """The part of 'condition' that is always evaluated, and before any other: its first || and && operand."""
    while isinstance(condition, ir.Op) and condition.name in ("lor", "land"):
        condition = condition.args[0]
    return condition


def is_flag_alone(test, flag):
    """True for the flag itself, or its comparison (equal or not) with a constant."""
    if isinstance(test, ir.Op) and test.name in ("eq", "ne") and isinstance(test.args[1], ir.Const):
        test = test.args[0]
    return isinstance(test, ir.Flag) and test.name == flag


def with_value(condition, value):
    """'condition' with the flag its first test reads replaced by 'value'."""
    if isinstance(condition, ir.Op) and condition.name in ("lor", "land", "eq", "ne"):
        return ir.Op(condition.name, (with_value(condition.args[0], value),) + tuple(condition.args[1:]),
                     condition.bits)
    return value


def bodies(node):
    """The lists of nodes inside 'node'."""
    if isinstance(node, structure.If):
        return [node.then, node.otherwise]
    if isinstance(node, structure.Loop):
        return [node.body]
    if isinstance(node, structure.Switch):
        return [body for _, body in node.cases]
    return []


def every_list(nodes):
    yield nodes
    for node in nodes:
        for body in bodies(node):
            yield from every_list(body)


class Life:
    """Where one flag is read later, over the tree, backwards, as the C runs it: 'statement' and 'end' say of a
    statement and of a way out of the function whether the C reads the flag there (and, of a statement, whether
    it always sets it). 'after' keeps, for each if, whether it is read once its condition has been evaluated, and
    for each call, whether it is read once the call has come back."""

    def __init__(self, flag, statement, end):
        self.flag = flag
        self.statement = statement
        self.end = end
        self.after = {}

    def nodes(self, nodes, live, leave=False, again=False):
        """Whether the flag is read from the start of 'nodes' on, given whether it is after them ('live') and
        where a break ('leave') and a continue ('again') go."""
        for node in reversed(nodes):
            live = self.node(node, live, leave, again)
        return live

    def node(self, node, live, leave, again):
        if isinstance(node, structure.Code):
            for statement in reversed(node.statements):
                if isinstance(statement, ir.Call):
                    self.after[id(statement)] = self.after.get(id(statement), False) or live
                reads, sets = self.statement(statement, self.flag)
                live = reads or (live and not sets)
            return live
        if isinstance(node, structure.If):
            after = self.nodes(node.then, live, leave, again)
            after = self.nodes(node.otherwise, live, leave, again) or after
            # (a loop is gone through more than once: what any pass found stands)
            self.after[id(node)] = self.after.get(id(node), False) or after
            return after or reads_flag(node.condition, self.flag)
        if isinstance(node, structure.Loop):
            tested = node.condition is not None and reads_flag(node.condition, self.flag)
            head = False
            while True:
                if node.kind == "do":
                    back = tested or head or live           # (a continue goes to the condition)
                    found = self.nodes(node.body, back, live, back)
                else:
                    found = self.nodes(node.body, head, live, head)
                    if node.kind == "while":
                        found = found or tested or live
                found = found or head
                if found == head:
                    return head
                head = found
        if isinstance(node, structure.Switch):
            # a case goes on into the next one; an index no case has goes on after the switch
            following = entered = live
            for _, body in reversed(node.cases):
                following = self.nodes(body, following, live, again)
                entered = entered or following
            return entered or reads_flag(node.value, self.flag)
        if isinstance(node, structure.End):
            return self.end(node.end, self.flag)
        if isinstance(node, structure.Break):
            return leave
        if isinstance(node, structure.Continue):
            return again
        if isinstance(node, structure.Mark):
            return live or reads_flag(node.value, self.flag)
        raise TypeError(f"not followed: {node!r}")


def find(tree, returns, statement, end):
    """({id of an if: the call to write as its test}, {id of the Code whose last statement is that call}, {id of
    each call to write alone}, Counter of what became of each call). 'returns(call)' gives the flag a call's C
    function returns, where it can be written in an expression, else None; 'statement' and 'end' are Life's."""
    calls, blocks, unread, counts = {}, set(), set(), Counter()
    lists = list(every_list(tree))
    seen = Counter(id(node) for nodes in lists for node in nodes)
    jumps = any(isinstance(node, (structure.Goto, structure.Label)) for nodes in lists for node in nodes)
    lives = {}

    def life(flag):
        if flag not in lives:
            lives[flag] = Life(flag, statement, end)
            lives[flag].nodes(tree, True)
        return lives[flag].after

    for nodes in lists:
        for position, node in enumerate(nodes):
            if not isinstance(node, structure.Code):
                continue
            for index, call in enumerate(node.statements):
                flag = returns(call) if isinstance(call, ir.Call) else None
                if flag is None:
                    continue
                if DROP_UNREAD and not jumps and not life(flag)[id(call)]:
                    counts[UNREAD] += 1
                    unread.add(id(call))
                    continue
                last = index == len(node.statements) - 1
                following = position + 1
                while last and following < len(nodes) and isinstance(nodes[following], structure.Code) \
                        and not nodes[following].statements:
                    following += 1
                test = next((later for later in nodes[position + 1:] if not isinstance(later, structure.Code)), None)
                direct = last and following < len(nodes) and nodes[following] is test
                found = verdict(node, test, direct, flag, jumps, seen, life)
                counts[found] += 1
                if found == WRITTEN and ENABLED:
                    calls[id(test)] = call
                    blocks.add(id(node))
    return calls, blocks, unread, counts


def verdict(block, test, direct, flag, jumps, seen, life):
    """What becomes of a call that returns 'flag', in 'block', whose next node that is no Code is 'test'
    ('direct': right after it)."""
    if not isinstance(test, structure.If) or not reads_flag(test.condition, flag):
        return NOT_TESTED
    if not direct:
        return BETWEEN
    if not is_flag_alone(first_test(test.condition), flag):
        return NOT_FIRST
    if count_reads(test.condition, flag) != 1:
        return AGAIN
    if jumps:
        return JUMPS
    if seen[id(block)] != 1 or seen[id(test)] != 1:
        return TWICE
    return LATER if life(flag)[id(test)] else WRITTEN
