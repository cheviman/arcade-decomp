"""
Name:        plain_check_structure.py
Description: checks that the C's if, loops, switch and control variables do what the program's jumps do, and that the
             passes after the writer leave them so (the profile's STRUCTURE_CHECK, which check_structure.py runs)
Version:     0.3.0
Created:     16-10-2026
Modified:    01-01-2027
Author:      Sebastian Toyos

Decompiles the game (and with --sound the sound program) into a scratch folder and, for every tree structure.py
makes (every way the decompiler tries, not only the one the C keeps), walks together, on every way they can go:
  - the function's blocks and jumps as they were before structure.py touched them: before it threads jumps, joins
    conditions and copies blocks (a loop entered at two places, small ends, ends joined into one, shared blocks),
  - the C's tree (structure.py and gotos.py).
Both are read as little programs of the same instructions: statements, tests, jumps, switches and ends. Between two
statements each condition either of them asks comes out both ways (a condition and its opposite, "a < b" and
"b <= a", agree, and one asked there by both comes out the same for both), and a switch takes each of its cases.
Both must then run the same statement, or end the same way. The places reached in the two, with the control
variables, are kept, so that every way is walked once and a loop needs no limit. The code a scenario never reaches
(the unused video routines) is checked this way too.

Then the C printed from each tree (emit.py and the CPU's writer) is read back and its shape compared with the
tree's: which ifs have an else and what is inside each branch, each loop's kind and body, each switch's cases and how many
labels they have, and every break, continue, goto and return. Not the conditions nor the statements in it.

And every stage after the writer (copies, open_ram, board_calls ... each pass of the profile's PLAINER) is compared
function by function with what it was given: a stage that only rewrites expressions (MAY_CHANGE_FLOW names the
others) must leave the same ifs, loops, switches, jumps and calls, a call keeping its place and taking, at most, one
new name everywhere. An if left with nothing in one branch may be written the other way round, asking the opposite.
A function the profile has rules written by hand for may differ by what those rules alone make of
it; each such one is listed. Three rewrites of a pass's own are followed here and listed too: a request called by
the name its entry's switch has for it (requests.py), a result written only where one is asked for (heads.py), and a
do loop written as a counted for loop (scratch.py). A call takes a new name only where the old function has gone and
did nothing but call the new one.

What it does not see: how the blocks were made from the ROM's code (the lifter and the passes on the IR); in the
text, the conditions and the statements themselves (a stage that only moves assignments into or out of a branch
goes unseen); what follows a switch for a value its table does not hold (a switch is walked over its table's values);
the functions named in tables of pointers; and whether a stage that changes the control flow, or a rule written by
hand, changes it rightly: only running the C tells that (check_same_c.py).

Usage: python tools/core/plain_check_structure.py --all OUT_DIR [--kept ROOT] [--late DIR] [--c DIR]
       python tools/core/plain_check_structure.py OUT_DIR [--sound] [--decompiled] [--keep FILE] [--list FILE]
       python tools/core/plain_check_structure.py --kept ROOT [--late DIR] [--c DIR] [--list FILE]
  --all    the whole check as three processes at once: the sound program; the main program up to records.py's step
           (--decompiled); and that step and the passes of PLAINER from what was kept of them (--kept)
  --kept   only records.py's step and the passes of PLAINER, by what a run of ROOT (with --all: this copy) kept of
           them, with no decompiling: ROOT/build/kept/last.pickle and the files of --late (ROOT/build/late)
  --c      the folder of ROOT with the written C: each function of it must be as the last pass left it
  --list   also writes to FILE every function whose control flow or calls a stage changes, and how
  --keep   also writes to FILE (pickle) every function as structure.py was given it, to try a change to
           structure.py or gotos.py on them without decompiling again
"""
import collections
import hashlib
import inspect
import itertools
import json
import pickle
import re
import runpy
import subprocess
import sys
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import game_profile  # noqa: E402  (the game's: its root)
ROOT = game_profile.ROOT

from decompiler import board_calls, copies, demand, emit, handed, leftovers, open_ram, plainer, records  # noqa: E402
from decompiler import gotos, native  # noqa: E402
from decompiler.cells import words  # noqa: E402
from decompiler.board_calls import Rewriting, Rule  # noqa: E402
from decompiler.leftovers import Unit  # noqa: E402
from decompiler import structure as tree_nodes  # noqa: E402
from v60 import ir  # noqa: E402

ASKS = 3         # times one side asks one condition between two statements before it counts as going round with nothing to do
STEPS = 4000     # tests and jumps between two statements, at most
OUTCOMES = 20000 # outcomes of the conditions between two statements, at most
# the functions of structure.py that change a function's blocks: what the tree is compared with is the blocks before the first
CHANGING = ("thread_jumps", "join_conditions", "split_small_exits", "split_shared_blocks", "split_loop_entries",
            "join_exits")
BUILT = "blocks_before_structure"    # the attribute that keeps them, copied with the function
# the stages after the writer, each a call over every function's C (the passes of the profile's PLAINER too)
STAGES = ((copies, "tidy_texts", "copies"), (open_ram, "open_texts", "open_ram"), (board_calls, "board_texts", "board_calls"),
          (leftovers, "tidy_texts", "leftovers"), (handed, "handed_texts", "handed"), (demand, "demanded_texts", "demand"),
          (records, "record_texts", "records"))
# those whose work is to change the control flow: theirs is only counted. Every other one must leave it as it was
MAY_CHANGE_FLOW = {
    "open_ram": "a record walked by its address is walked by pointer and element",
    "board_calls": "what only the board needed goes, and what it did by hand is one call",
    "demand": "what no routine reads of what they give one another goes, with what worked it out",
    "places": "a loop over places of the screen or of the data is a loop over what is there",
    "loops": "loops and steps as a person writes them",
    "results": "what a function hands back is its result: returns come where the value is known",
    "flags": "what is only true or false is a bool: \"if (x) return true; return false;\" is \"return x;\"",
    "board": "copies, clears and screen loops written by hand are one call each",
    "repeated": "the same code once: joined branches and cases, and parts made functions",
}
MOVE_CODE = ("board_calls", "demand", "repeated")
DEFINITION = re.compile(r"^[A-Za-z_][\w \*]*?\b(\w+)\([^;{]*\)\s*\n\{", re.M)


def unwrapped(text):
    """"uint16_t BOARD_ORIGINAL(check_rom)(void)" is check_rom's definition."""
    return re.sub(r"\b[A-Z]+_ORIGINAL\((\w+)\)", r"\1", text)


def definitions(texts):
    """{function's name: its C} of a stage's {key: C of a function}."""
    return {found.group(1): text for text in texts.values() if (found := DEFINITION.search(unwrapped(text)))}


class Spin(Exception):
    pass


class TooMany(Exception):
    pass


# ---- the two programs ----

def statement_text(statement):
    if isinstance(statement, ir.Call) and statement.address is None and statement.return_address is None:
        return f"call {statement.target!r}"    # (join_exits: a jump on into a function is that call, then the way back)
    return repr(statement)


def end_code(end):
    if isinstance(end, ir.TailCall) and end.entry is None:
        return [("do", f"call {end.target!r}"), ("end", "Return()")]
    return [("end", repr(end))]


def linked(code, places):
    """'code' with the places of its jumps in place of their names. A jump to nothing says so."""
    def at(name):
        if name in places:
            return places[name]
        code.append(("end", f"jump to nowhere: {name!r}"))
        places[name] = len(code) - 1
        return places[name]
    index = 0
    while index < len(code):
        instruction = code[index]
        if instruction[0] == "jump":
            code[index] = ("jump", at(instruction[1]))
        elif instruction[0] == "if":
            code[index] = ("if", instruction[1], at(instruction[2]), at(instruction[3]))
        elif instruction[0] == "switch":
            code[index] = ("switch", instruction[1], {value: at(name) for value, name in instruction[2].items()})
        index += 1
    return code


def graph_code(function):
    """The function's blocks as one list of instructions, its entry first."""
    code, places = [], {}
    for label in [function.entry] + [label for label in function.blocks if label != function.entry]:
        block = function.blocks[label]
        places[label] = len(code)
        code += [("do", statement_text(statement)) for statement in block.statements]
        end = block.end
        if isinstance(end, ir.Goto):
            code.append(("jump", end.target))
        elif isinstance(end, ir.Branch):
            code.append(("if", end.condition, end.target, end.otherwise))
        elif isinstance(end, ir.Switch):
            code.append(("switch", end.address, dict(end.cases)))
        else:
            code += end_code(end)
    return linked(code, places)


def tree_code(tree):
    """The C's tree as one list of instructions, as the C runs it."""
    code, places, numbers = [], {}, itertools.count()

    def new():
        return ("at", next(numbers))

    def here(name):
        places[name] = len(code)

    def emit(nodes, leave, again):
        for node in nodes:
            if isinstance(node, tree_nodes.Code):
                code.extend(("do", statement_text(statement)) for statement in node.statements)
            elif isinstance(node, tree_nodes.Label):
                here(("label", node.label))
            elif isinstance(node, tree_nodes.Goto):
                code.append(("jump", ("label", node.label)))
            elif isinstance(node, tree_nodes.Mark):
                code.append(("mark", node.name, node.value))
            elif isinstance(node, tree_nodes.End):
                code.extend(end_code(node.end))
            elif isinstance(node, tree_nodes.Break):
                code.append(("jump", leave))
            elif isinstance(node, tree_nodes.Continue):
                code.append(("jump", again))
            elif isinstance(node, tree_nodes.If):
                then, otherwise, after = new(), new(), new()
                code.append(("if", node.condition, then, otherwise))
                here(then)
                emit(node.then, leave, again)
                code.append(("jump", after))
                here(otherwise)
                emit(node.otherwise, leave, again)
                here(after)
            elif isinstance(node, tree_nodes.Loop):
                top, test, body, out = new(), new(), new(), new()
                here(top)
                if node.kind == "while":
                    code.append(("if", node.condition, body, out))
                    here(body)
                emit(node.body, out, test)
                here(test)
                code.append(("if", node.condition, top, out) if node.kind == "do" else ("jump", top))
                here(out)
            elif isinstance(node, tree_nodes.Switch):
                out, bodies = new(), [new() for _ in node.cases]
                values = [value for found, _ in node.cases for value in found]
                if len(values) != len(set(values)):
                    code.append(("end", f"switch with a case twice: {sorted(values, key=repr)}"))
                code.append(("switch", node.value,
                             {value: place for place, (found, _) in zip(bodies, node.cases) for value in found}))
                for place, (_, body) in zip(bodies, node.cases):
                    here(place)
                    emit(body, out, again)
                code.append(("jump", out))
                here(out)
            else:
                raise SystemExit(f"a node the check does not know: {node!r}")
    emit(tree, "a break outside a loop", "a continue outside a loop")
    code.append(("end", "off the end"))
    return linked(code, places)


# ---- walking them ----

def question(condition):
    """(what is asked, whether the answer is turned round): a condition and its opposite ask the same."""
    if isinstance(condition, ir.Op):
        name, args = condition.name, condition.args
        if name in ("lt", "ult"):
            return (name, args[0], args[1]), False
        if name in ("le", "ule"):
            return ("lt" if name == "le" else "ult", args[1], args[0]), True
        if name in ("eq", "ne"):
            return ("eq", args[0], args[1]), name == "ne"
    return ("value", condition), False


def test(condition, controls, ask):
    if isinstance(condition, ir.Control):
        return controls.get(condition.name, False)
    if isinstance(condition, ir.Const):
        return condition.value != 0
    if isinstance(condition, ir.Op):
        name, args = condition.name, condition.args
        if name == "lor":
            return any(test(arg, controls, ask) for arg in args)
        if name == "land":
            return all(test(arg, controls, ask) for arg in args)
        if name in ("eq", "ne") and args[1] == ir.Const(0, 1) and args[0].bits == 1:
            value = test(args[0], controls, ask)
            return not value if name == "eq" else value
    key, turned = question(condition)
    return ask(key, (False, True)) != turned


def case_asked(value, controls, ask, values):
    """The case a switch goes to. "switch (x ? CASE : v)" (gotos.py: a jump into one of its cases) goes to CASE
    while the control variable x is set, else where v takes it."""
    if isinstance(value, ir.Op) and value.name == "select":
        control, case, rest = value.args
        return case.value if test(control, controls, ask) else case_asked(rest, controls, ask, values)
    return ask(("switch", value), values)


def run(code, place, controls, ask):
    """Runs from 'place' to the next statement or end: (what happens, the place after it, the controls)."""
    for _ in range(STEPS):
        instruction = code[place]
        kind = instruction[0]
        if kind == "do":
            return instruction, place + 1, controls
        if kind == "end":
            return instruction, None, controls
        if kind == "jump":
            place = instruction[1]
        elif kind == "if":
            place = instruction[2] if test(instruction[1], controls, ask) else instruction[3]
        elif kind == "mark":
            controls = {**controls, instruction[1]: test(instruction[2], controls, ask)}
            place += 1
        else:
            cases = instruction[2]
            value = case_asked(instruction[1], controls, ask, tuple(sorted(cases, key=repr)))
            if value not in cases:
                return ("end", f"no case {value!r}"), None, controls
            place = cases[value]
    raise Spin


class Outcomes:
    """The outcomes of the conditions asked between two statements, gone through one combination at a time. The n-th
    time either side asks a condition it gets the same answer."""

    def __init__(self):
        self.made = []       # [key, the answers it has, the one it has now], in the order first asked
        self.places = {}     # key -> its place in 'made'
        self.differ = None   # a switch whose cases are not the same in both

    def side(self):
        asked = collections.Counter()

        def ask(key, answers):
            number = asked[key]
            asked[key] += 1
            if number >= ASKS:
                raise Spin
            place = self.places.get((key, number))
            if place is None:
                place = self.places[(key, number)] = len(self.made)
                self.made.append([(key, number), answers, 0])
            _, found, now = self.made[place]
            if found != answers:
                self.differ = f"cases {list(found)} in the blocks, {list(answers)} in the C"
            return found[now]
        return ask

    def next(self):
        while self.made and self.made[-1][2] == len(self.made[-1][1]) - 1:
            del self.places[self.made.pop()[0]]
        if not self.made:
            return False
        self.made[-1][2] += 1
        return True


def step(code, place, controls, outcomes):
    try:
        return run(code, place, controls, outcomes.side())
    except Spin:
        return ("spin", "goes round with nothing to run"), None, controls


def compare(graph, tree, walked):
    """The first way the two do not do the same, as text, or None. 'walked' takes how much was looked at."""
    start = (0, 0, ())
    seen = {start: None}    # state -> (the state before, what happened on the way)
    pending = [start]
    reached, written = set(), set()
    while pending:
        state = pending.pop()
        place, other, controls = state
        outcomes, count = Outcomes(), 0
        while True:
            count += 1
            if count > OUTCOMES:
                raise TooMany
            first, after, _ = step(graph, place, {}, outcomes)
            second, after_other, kept = step(tree, other, dict(controls), outcomes)
            walked["ways"] += 1
            if first != second or outcomes.differ:
                events = [first_text(first, second, outcomes)]
                while seen[state] is not None:
                    state, happened = seen[state]
                    events.append(happened[1][:100])
                return f"after {len(events) - 1} statements ({' | '.join(reversed(events[1:4]))}): {events[0]}"
            if after is not None:
                reached.add(after - 1)
                written.add(after_other - 1)
                following = (after, after_other, tuple(sorted(kept.items())))
                if following not in seen:
                    seen[following] = (state, first)
                    pending.append(following)
            if not outcomes.next():
                break
    for code, found, what in ((graph, reached, "blocks"), (tree, written, "tree")):
        statements = sum(1 for instruction in code if instruction[0] == "do")
        walked[f"statements in the {what}"] += statements
        walked[f"statements in the {what} run"] += len(found)
    walked["places"] += len(seen)
    return None


def first_text(first, second, outcomes):
    if outcomes.differ and first == second:
        return outcomes.differ
    return f"the blocks do {first[1][:160]!r} and the C does {second[1][:160]!r}"


# ---- the C printed from a tree: its shape ----

TOKEN = re.compile(r"/\*.*?\*/|//[^\n]*|\"(?:\\.|[^\"\\])*\"|'(?:\\.|[^'\\])*'|\w+"
                   r"|==|!=|<<=|>>=|<<|>>|<=|>=|->|&&|\|\||\S", re.S)


class Reader:
    """Reads a function's C for its control flow: the ifs, loops, switches and jumps, as nested tuples."""

    def __init__(self, text, calls=frozenset(), conditions=False, elses=False):
        self.tokens = [token for token in TOKEN.findall(text) if not token.startswith(("/*", "//"))]
        self.at = 0
        self.calls = calls    # the functions whose calls are items too
        self.conditions = conditions    # an if keeps its condition's tokens too, after its branches
        self.elses = elses    # an else is marked, whatever it holds

    def peek(self, ahead=0):
        return self.tokens[self.at + ahead] if self.at + ahead < len(self.tokens) else None

    def take(self):
        self.at += 1
        return self.tokens[self.at - 1]

    def past(self, stop):
        """Takes up to and with the first 'stop' outside brackets: the calls in it, each where its arguments end,
        so that one written inside another's arguments comes before it, as it runs."""
        depth, found, open_calls = 0, [], []
        while True:
            token = self.take()
            if depth == 0 and token == stop:
                return found
            if token in ("(", "[", "{"):
                depth += 1
                if token == "(" and self.at >= 2 and self.tokens[self.at - 2] in self.calls:
                    open_calls.append((depth, self.tokens[self.at - 2]))
            elif token in (")", "]", "}"):
                if token == ")" and open_calls and open_calls[-1][0] == depth:
                    found.append(("call", open_calls.pop()[1]))
                depth -= 1

    def body(self):
        while self.peek() != "{":
            self.take()
        return self.statement()

    def statement(self):
        """The shape of one statement: the items a block's statements leave."""
        token = self.peek()
        if token == "{":
            self.take()
            found = []
            while self.peek() != "}":
                found += self.statement()
            self.take()
            return found
        if token in ("if", "while", "for", "switch"):
            self.take()
            self.take()
            start = self.at
            found = self.past(")")
            condition = tuple(self.tokens[start:self.at - 1])
            if token == "switch":
                return found + [("switch", self.cases())]
            inner = tuple(self.statement())
            if token != "if":
                return found + [("loop", inner, token)]
            otherwise = ()
            if self.peek() == "else":
                self.take()
                otherwise = tuple(self.statement())
                if self.elses:
                    otherwise = (("its else",), *otherwise)
            return found + [("if", inner, otherwise, condition) if self.conditions else ("if", inner, otherwise)]
        if token == "do":
            self.take()
            inner = tuple(self.statement())
            found = self.past(";")
            return found + [("loop", inner, "do")]
        if token in ("break", "continue", "return", "goto"):
            self.take()
            return self.past(";") + [(token,)]
        if self.peek(1) == ":" and token not in ("case", "default"):
            self.take()
            self.take()
            return [("label",)]
        return self.past(";")

    def cases(self):
        self.take()
        groups, labels, items = [], 0, []
        while self.peek() != "}":
            if self.peek() in ("case", "default"):
                if items:
                    groups.append((labels, tuple(items)))
                    labels, items = 0, []
                labels += self.take() == "case"
                self.past(":")
            else:
                items += self.statement()
        self.take()
        if labels or items:
            groups.append((labels, tuple(items)))
        return tuple(groups)


def joined_cases(cases):
    """(labels, items) with the cases that have nothing of their own joined to the one they run into."""
    groups, labels = [], 0
    for found, items in cases:
        labels += found
        if items:
            groups.append((labels, tuple(items)))
            labels = 0
    if labels:
        groups.append((labels, ()))
    return tuple(groups)


def case_labels(node, read32):
    """{case value: how many labels the writer gives it}, for a switch written on the index into a table: one for each
    entry that holds the value (the writer's own two ways to the index, on the table); or None, one label a value."""
    values = [value for found, _ in node.cases for value in found]
    found = emit.switch_index(node.value, values, read32) if read32 else None
    if found is None and emit.WORD_CODE_TABLES and emit.offset_switch(node.value, values) is None:
        found = emit.word_table_index(node.value, values)
    return None if found is None else {value: len(numbers) for value, numbers in found[1].items()}


def tree_shape(nodes, read32=None):
    """The same items, from the tree."""
    out = []
    for node in nodes:
        if isinstance(node, tree_nodes.Code):
            for statement in node.statements:
                if isinstance(statement, ir.Call) and isinstance(statement.address, ir.Op) \
                        and statement.address.name == "case_key":    # (a table of calls: a switch in the C)
                    by_target = {}
                    for value, target in getattr(statement, "cases", {}).items():
                        by_target.setdefault(target, []).append(value)
                    # one group a function, in the order of its lowest case, as the writer puts them
                    out.append(("switch", tuple((len(values), (("break",),))
                                                for values in sorted(by_target.values(), key=min))))
        elif isinstance(node, tree_nodes.If):
            otherwise = tree_shape(node.otherwise, read32)
            if node.then and node.otherwise:    # (seen though the else holds nothing but statements)
                otherwise = [("its else",), *otherwise]
            out.append(("if", tuple(tree_shape(node.then, read32)), tuple(otherwise)))
        elif isinstance(node, tree_nodes.Loop):
            out.append(("loop", tuple(tree_shape(node.body, read32)),
                        {"forever": "for", "while": "while", "do": "do"}[node.kind]))
        elif isinstance(node, tree_nodes.Switch):
            labels = case_labels(node, read32)
            out.append(("switch", joined_cases(
                (sum(labels[value] for value in values) if labels else len(values), tree_shape(body, read32))
                for values, body in node.cases)))
        elif isinstance(node, tree_nodes.End):
            out.append(("return",))
        elif isinstance(node, (tree_nodes.Break, tree_nodes.Continue, tree_nodes.Goto, tree_nodes.Label)):
            out.append((type(node).__name__.lower(),))
    return out


def shape_differs(text, tree, read32=None):
    """What the function's C and its tree do not have alike, or None."""
    name = re.search(r"^[A-Za-z_][\w \*]*?\b\w+\(", text, re.M)
    written, expected = Reader(text[name.start():], elses=True).body(), tree_shape(tree, read32)
    for items in (written, expected):    # (running off the end returns as well: the writer drops that return)
        if items and items[-1] == ("return",):
            items.pop()
    if written == expected:
        return None
    a, b = shape_counts(expected, collections.Counter()), shape_counts(written, collections.Counter())
    return ", ".join(f"{kind} {a[kind]} -> {b[kind]}" for kind in sorted(set(a) | set(b)) if a[kind] != b[kind]) \
        or "the same counts, nested or in an order of their own"


def shape_counts(items, found):
    for item in items:
        found[item[0]] += 1
        if item[0] == "if":
            found["else"] += bool(item[2])
            shape_counts(item[1], found)
            shape_counts(item[2], found)
        elif item[0] == "loop":
            found[f"{item[2]} loop"] += 1
            shape_counts(item[1], found)
        elif item[0] == "switch":
            for labels, body in item[1]:
                found["case"] += labels
                shape_counts(body, found)
    return found


# ---- the stages after the writer ----

def apart(items, calls, marked=False):
    """'items' without the calls, which go into 'calls' in order; 'marked': each leaves a mark with no name where it
    was."""
    out = []
    for item in items:
        if item[0] == "call":
            calls.append(item[1])
            if marked:
                out.append(("call",))
        elif item[0] == "if":
            out.append(("if", apart(item[1], calls, marked), apart(item[2], calls, marked)))
        elif item[0] == "loop":
            out.append(("loop", apart(item[1], calls, marked), item[2]))
        elif item[0] == "switch":
            out.append(("switch", tuple((labels, apart(body, calls, marked)) for labels, body in item[1])))
        else:
            out.append(item)
    return tuple(out)


OPPOSITES = {"==": "!=", "!=": "==", "<": ">=", ">=": "<", ">": "<=", "<=": ">"}


def opposite(one, other):
    """Whether one condition is the other's opposite, as written: "x == 2u" and "x != 2u", "x == 0u" and "x"."""
    for a, b in ((one, other), (other, one)):
        if a == ("!", *b):
            return True
        depth, found = 0, []
        for at, token in enumerate(a):
            depth += (token in ("(", "[")) - (token in (")", "]"))
            if depth == 0 and token in OPPOSITES:
                found.append(at)
            if depth == 0 and token in ("&&", "||", "?", "="):
                return False
        if len(found) == 1:
            at = found[0]
            if b == (*a[:at], OPPOSITES[a[at]], *a[at + 1:]):
                return True
            if a[at] == "==" and a[at + 1:] in (("0u",), ("0",)) and b == a[:at]:
                return True
    return False


def turned(items, others):
    """'items' (read with their conditions) with each if that has nothing in one branch written the other way round,
    where 'others' has it so and asks the opposite."""
    if len(items) != len(others) or any(item[0] != other[0] for item, other in zip(items, others)):
        return items
    out = []
    for item, other in zip(items, others):
        if item[0] == "if":
            then, otherwise = list(item[1]), list(item[2])
            if bool(then) != bool(otherwise) and bool(then) == bool(other[2]) and bool(otherwise) == bool(other[1]) \
                    and opposite(item[3], other[3]):
                then, otherwise = otherwise, then
            item = ("if", tuple(turned(then, other[1])), tuple(turned(otherwise, other[2])), item[3])
        elif item[0] == "loop":
            item = ("loop", tuple(turned(item[1], other[1])), item[2])
        elif item[0] == "switch" and len(item[1]) == len(other[1]):
            item = ("switch", tuple((labels, tuple(turned(body, found[1])))
                                    for (labels, body), found in zip(item[1], other[1])))
        out.append(item)
    return out


def switches(items):
    """The labels of each case of each switch, in order."""
    found = []
    for item in items:
        if item[0] == "if":
            found += switches(item[1]) + switches(item[2])
        elif item[0] == "loop":
            found += switches(item[1])
        elif item[0] == "switch":
            found.append(tuple(labels for labels, _ in item[1]))
            for _, body in item[1]:
                found += switches(body)
    return found


def what_changed(before, after):
    """In words, how two shapes (Stages.shape) of a function differ."""
    a, b = shape_counts(before[0], collections.Counter()), shape_counts(after[0], collections.Counter())
    said = [f"{kind} {a[kind]} -> {b[kind]}" for kind in sorted(set(a) | set(b)) if a[kind] != b[kind]]
    was, now = collections.Counter(before[1]), collections.Counter(after[1])
    for mark, found in (("calls no more", was - now), ("calls now", now - was)):
        if found:
            said.append(f"{mark} " + ", ".join(f"{name} x{many}" if many > 1 else name for name, many in sorted(found.items())))
    if before[0] != after[0] and not (a - b or b - a):
        said.append("the same statements, nested or in an order of their own")
    elif before[1] != after[1] and not (was - now or now - was):
        said.append("the same calls in another order")
    elif before[2] != after[2] and not said:
        said.append("a call is in another place")
    return "; ".join(said) or "the same, by other names"


def ruled(text, rules):
    """The function's C with only the rules the profile writes for it applied, by the engine the stages apply them
    with."""
    unit = Unit(text)
    rewriting = Rewriting(unit.function)
    for rule in rules:
        rewriting.apply(Rule(*rule))
    rewriting.tidy()
    return unit.text()


def stretches(stage, said, name):
    """[(what a function's C has, what it has instead)]: what the pass's file of rules writes by hand for it, for the
    passes that take their rules as stretches of text."""
    key = {"heads": "REWRITTEN", "wholes": "LINES", "cells": "FUNCTIONS", "by_name": "FUNCTIONS", "scratch": "TEXTS",
           "native": "TEXTS"}.get(stage)
    found = said.get(key, {}).get(name, ()) if key else ()
    if isinstance(found, dict):    # (the stretches of each way the passes before may have written it)
        found = [one for some in found.values() for one in some]
    return [(old, new) for old, new, *_ in found]


def with_rules(stage, said, name, text):
    """(the function's C with the pass's hand-written rules applied to it, whether any was)"""
    used = False
    for old, new in stretches(stage, said, name):
        for one in [old] if isinstance(old, str) else [each for each in old if each]:
            pattern = words(one)
            if pattern.search(text):
                text, used = pattern.sub(lambda found, new=new: new, text), True
                break
    if stage in ("by_name", "native"):
        for pattern, new, *_ in said.get("EVERYWHERE", ()):
            text, many = re.subn(pattern, new, text, flags=re.M)
            used = used or many > 0
    return text, used


def cases_of(text):
    """{the label: the function called} of an entry that is a switch of calls"""
    cases, labels = {}, []
    for line in text.split("\n"):
        label = re.match(r"\s*case (\w+):$", line)
        called = re.match(r"\s*(?:return )?(\w+)\(", line)
        if label:
            labels.append(label[1])
        elif called and labels:
            cases.update(dict.fromkeys(labels, called[1]))
            labels = []
    return cases


def dispatched(text, entries, functions):
    """The function's C with each call of an entry going to what the entry's own switch calls for the number put
    before it (requests.py's ENTRIES {entry: variable}), read from the entry as it was."""
    for entry, variable in entries.items():
        if entry not in functions:
            continue
        cases = cases_of(functions[entry])
        put, out, at = None, [], 0
        for found in re.finditer(rf"\b{re.escape(variable)} = (\w+);|(?<!\w){entry}\(", text):
            if found[1] is not None:
                put = found[1]
            elif put in cases:
                out += [text[at:found.start()], cases[put] + "("]
                at = found.end()
        text = "".join(out) + text[at:]
    return text


def written_out(text, name, function):
    """The function's C with each call of 'name' that is a line of its own replaced by the lines of 'name', whose
    result nothing takes there."""
    body = function[function.index("\n{\n") + 3:function.rindex("\n}")]
    body = re.sub(r"^\t(?:const )?(?:struct )?\w+ \**\w+(?: = [^;]*)?(?:, \**\w+(?: = [^;]*)?)*;\n", "", body, flags=re.M)
    body = re.sub(r"\n\treturn(?: [^;()\n]*)?;$", "", body)
    return re.sub(rf"^(\t+){name}\([^\n]*\);$",
                  lambda found: "\n".join(found[1] + line[1:] if line else "" for line in body.split("\n")), text,
                  flags=re.M)


def unguarded(text):
    """The function's C without "if (p != NULL)" around what only writes where its parameter p leads (heads.py)."""
    head = DEFINITION.search(text)
    params = set(re.findall(r"\*(\w+)\s*[,)]", head[0])) if head else set()
    return re.sub(r"^(\t*)if \((\w+) != NULL\)\n\t+(\*\2 = [^;\n]*;)$",
                  lambda found: found[1] + found[3] if found[2] in params else found[0], text, flags=re.M)


def counted_as_do(text):
    """A for loop from a number to a number whose condition is true at its start runs as the do loop with the same
    body does: written as that (loops.py again, after scratch.py has made the counter a variable)."""
    head = re.compile(r"^(\t*)for \((?:u?int(?:8|16|32)_t )?([\w.]+) = (\d+); \2 (!=|<|>) (\d+); [^\n]*\)\n\1\{$", re.M)
    at = 0
    while True:
        found = head.search(text, at)
        if not found:
            return text
        first, last = int(found[3]), int(found[5])
        end = text.find(f"\n{found[1]}}}", found.end())
        at = found.end()
        if end >= 0 and {"!=": first != last, "<": first < last, ">": first > last}[found[4]]:
            tail = end + len(found[1]) + 2
            text = (text[:found.start()] + f"{found[1]}do\n{found[1]}{{" + text[found.end():tail]
                    + f" while ({found[2]} != {last});" + text[tail:])
            at = found.start() + len(found[1])


class Stages:
    """What each stage after the writer does to every function's control flow and calls."""

    def __init__(self):
        self.names, self.read = set(), {}
        self.lines, self.problems, self.unread = [], [], 0
        self.by_hand = []    # the changes a rule written for the function accounts for in full
        self.by_step = []    # the changes that are a rewrite of the stage's own, checked here on its own terms
        self.at_rules = {}    # {function: (its C before native.py's rules by hand, and after)}
        self.changes = []    # (stage, function, what): every function whose control flow or calls a stage changes

    def ruled_shape(self, text, rules):
        try:
            return self.shape(ruled(text, rules))
        except Exception:    # (a rule that does not apply on its own accounts for nothing)
            return None

    def items(self, text):
        """The function's C read for its control flow, its calls and its ifs' conditions."""
        found = self.read.get(text)
        if found is None:
            try:
                definition = DEFINITION.search(text)
                found = Reader(text[definition.start():], self.names, conditions=True).body()
                while found and found[-1] == ("return",):    # (running off the end returns as well)
                    found.pop()
            except (IndexError, AttributeError):
                self.unread += 1
                found = [("not read", text)]
            self.read[text] = found
        return found

    def shape(self, text, items=None):
        """(its control flow, the functions it calls in the order written, its control flow with a mark at each call)"""
        calls = []
        items = self.items(text) if items is None else items
        return apart(items, calls), tuple(calls), apart(items, [], marked=True)

    def reached(self, text, result, renamed):
        """Whether two C texts of a function have the same control flow and calls, taking the stage's new names."""
        goal = self.shape(result)
        for items in (None, turned(self.items(text), self.items(result))):
            flow, calls, places = self.shape(text, items)
            if (flow, tuple(renamed.get(call, call) for call in calls), places) == goal:
                return True
        return False

    def explained(self, stage, name, old, new, said, renamed):
        """What accounts for a change in a function by a stage whose work is not to change the flow: "rule" (the pass's
        rules written by hand, applied to what it was given), "step" (a rewrite of its own, followed here) or None."""
        text, by_rule = with_rules(stage, said, name, old[name])
        results = [new[name]]
        texts = [text]
        if stage == "requests":
            entries = said.get("ENTRIES", {})
            texts.append(dispatched(text, entries, old))
            # a function of an entry's switch that puts the request itself now is written out where it was called
            # by its name and nothing was to be put
            for entry, variable in entries.items():
                for called in sorted(set(cases_of(old.get(entry, "")).values())):
                    if called in old and called in new and f"{variable} = " in new[called] \
                            and f"{variable} = " not in old[called]:
                        texts.append(written_out(texts[-1], called, old[called]))
        if stage == "heads":
            results.append(unguarded(new[name]))
        if stage == "scratch":
            texts.append(counted_as_do(text))
            results.append(counted_as_do(new[name]))
        if any(self.reached(one, result, renamed) for one in texts for result in results):
            return "rule" if by_rule else "step"
        # (native.py's rules are written over its C half done: what it had then, and has after them)
        if stage == "native" and name in self.at_rules:
            first, last = self.at_rules[name]
            if self.reached(old[name], first, renamed) and self.reached(last, new[name], renamed):
                return "rule"
        return None

    def forwards(self, name, functions):
        """The function that 'name' only calls, when that is all it does."""
        if name not in functions:
            return None
        flow, calls, _ = self.shape(functions[name])
        return calls[0] if len(calls) == 1 and all(item[0] == "return" for item in flow) else None

    def compare(self, stage, before, after, written=None, shared=(), said=None):
        """'written' {function: its rules} and 'shared' (rules for every function): the profile's, written by hand, as
        records.py and leftovers.py take them; 'said': the file of rules of a pass of PLAINER"""
        old, new = definitions(before), definitions(after)
        self.names |= set(old) | set(new)
        pairs = {}
        for name in old.keys() & new.keys():
            if old[name] == new[name]:
                continue
            was, now = self.shape(old[name]), self.shape(new[name])
            if was != now:    # (an if left with nothing in one branch is written the other way round)
                was = self.shape(old[name], turned(self.items(old[name]), self.items(new[name])))
            pairs[name] = was, now
        flow = sorted(name for name, (a, b) in pairs.items() if a[0] != b[0])
        # the calls: the same ones in the same order, or each by one new name everywhere (a call gone to the
        # function that does the work): no call of the old name left, and no name taking the place of another that
        # is renamed too
        renamed = collections.defaultdict(set)
        for a, b in pairs.values():
            if len(a[1]) == len(b[1]):
                for was, now in zip(a[1], b[1]):
                    if was != now:
                        renamed[was].add(now)
        bodies = [(name, text[DEFINITION.search(unwrapped(text)).end():]) for name, text in new.items()] if renamed else []
        wrong = {was for was, found in renamed.items() if len(found) > 1 or found & renamed.keys()
                 or any(re.search(rf"\b{was}\(", body) for name, body in bodies if name != was)}
        accepted = {was: next(iter(found)) for was, found in renamed.items() if was not in wrong}
        calls = sorted(name for name, (a, b) in pairs.items() if len(a[1]) != len(b[1])
                       or any(was != now and was in wrong for was, now in zip(a[1], b[1])))
        # the same calls somewhere else: into a branch, out of a loop, past another jump
        moved = sorted(name for name, (a, b) in pairs.items()
                       if a[0] == b[0] and len(a[1]) == len(b[1]) and a[2] != b[2])
        if accepted:
            self.changes.append((stage, "*", "calls by a new name everywhere: "
                                 + ", ".join(f"{was} -> {now}" for was, now in sorted(accepted.items()))))
        self.changes += [(stage, name, what_changed(*pairs[name]))
                         for name in sorted(set(flow) | set(moved) | set(calls))]
        self.changes += [(stage, name, "a new function") for name in sorted(new.keys() - old.keys())]
        self.changes += [(stage, name, "gone: it called " + (", ".join(self.shape(old[name])[1]) or "nothing"))
                         for name in sorted(old.keys() - new.keys())]
        self.lines.append(f"{stage:12} {len(pairs):5} changed, {len(new.keys() - old.keys()):4} new, "
                          f"{len(old.keys() - new.keys()):4} gone; control flow changed in {len(flow):4}, "
                          f"calls in {len(calls):4}, where a call is in {len(moved):4}"
                          + ("  (its work)" if stage in MAY_CHANGE_FLOW else ""))
        if stage not in MAY_CHANGE_FLOW:
            found = [(name, "its control flow is not what it was") for name in flow]
            found += [(name, "its calls are not what they were") for name in calls if name not in flow]
            found += [(name, "a call is not where it was") for name in moved]
            for name, what in found:
                rules = [*(written or {}).get(name, ()), *shared]
                how = "rule" if rules and self.ruled_shape(old[name], rules) == pairs[name][1] else None
                if not how and said is not None:
                    how = self.explained(stage, name, old, new, said, accepted)
                {"rule": self.by_hand, "step": self.by_step, None: self.problems}[how].append(f"{stage}: {name}: {what}")
            # a new name is only good for a call where the old function has gone and did nothing but call the new one
            for was, now in sorted(accepted.items()):
                found, seen = was, set()
                while found not in (now, None) and found not in seen:
                    seen.add(found)
                    found = self.forwards(found, old)
                if was in new or found != now:
                    self.problems.append(f"{stage}: {was}: its callers call {now} now, and it is "
                                         + ("still there" if was in new else "not only a call of that"))
        elif stage not in MOVE_CODE:
            self.problems += [f"{stage}: {name}: a switch's cases are not what they were" for name in flow
                              if switches(pairs[name][0][0]) != switches(pairs[name][1][0])]


def watch_stages(stages):
    """Makes each stage after the writer compare what it was given with what it hands back."""
    by_rules = native.rewritten

    def rewritten(text, pairs, function, wrong):
        done = by_rules(text, pairs, function, wrong)
        stages.at_rules[function] = (text, done)
        return done
    native.rewritten = rewritten
    for module, name, stage in STAGES:
        original = getattr(module, name)

        def watched(texts, *args, original=original, stage=stage, signature=inspect.signature(original), **options):
            before = dict(texts)
            result = original(texts, *args, **options)
            # the profile's own rules come as "table" (LEFTOVERS) or as "rules" (RECORDS: {function: [rule]})
            given = signature.bind(texts, *args, **options).arguments
            table = given.get("table") if stage == "leftovers" else None
            written = table.get("functions") if table else given.get("rules")
            stages.compare(stage, before, result if isinstance(result, dict) else result[0], written,
                           table.get("expressions", ()) if table else ())
            return result
        setattr(module, name, watched)
    passes = plainer.plainer_texts

    def one_at_a_time(texts, prototypes, parts, opened, names, rules):
        for name in names:
            before = dict(texts)
            texts, prototypes = passes(texts, prototypes, parts, opened, [name], rules)
            file = Path(rules) / f"{name}.py"
            said = runpy.run_path(str(file)) if name not in MAY_CHANGE_FLOW and file.exists() else {}
            # (halves.py and its like take rules as records.py does; the others as stretches of text)
            taken = name not in ("heads", "wholes", "cells", "by_name", "scratch", "native") and said.get("FUNCTIONS")
            stages.compare(name, before, texts, taken if isinstance(taken, dict) else None, said=said)
        return texts, prototypes
    plainer.plainer_texts = one_at_a_time


# ---- the passes a run has kept ----

def stamp(*paths):
    return hashlib.sha1(b"".join(path.read_bytes() for path in paths if path.exists())).hexdigest()[:12]


def kept_stages(root, late, stages):
    """Compares records.py's step and the passes after it by what a run of 'root' kept of them, with no decompiling:
    build/kept/last.pickle (what records.py takes: that step is done again) and late/NAME.KEY.pickle (what each pass
    left). Gives (the passes whose file is not what the code of 'root' would write now, what records.py takes, what the
    last pass left)."""
    from konami_cpu import decompile as konami, emit as konami_emit
    from decompiler import pointers
    sys.path.append(str(root / "build"))    # (what the kept files name beside the tools)
    sys.setrecursionlimit(20000)
    source = root / "build/kept/last.pickle"
    # (pickle: files a run on this computer wrote for itself; never give this one from anywhere else)
    texts, prototypes, parts, opened, held, state = pickle.loads(source.read_bytes())
    taken, left = fingerprint(texts), {}
    konami.configure()
    vars(pointers).update(state)
    konami_emit.use_memory_map(held["known"])
    key = stamp(source, root / "tools/core/konami_cpu/decompile.py", root / "tools/core/decompiler/records.py",
                *sorted((root / "tools/record_rules").glob("*.py")))
    turns, stale = collections.Counter(), []

    def passes(texts, prototypes, parts, opened, names, rules):
        nonlocal key
        for name in names:
            turns[name] += 1
            label = name if turns[name] == 1 else f"{name}_again"
            files = stamp(root / f"tools/core/decompiler/{name}.py", root / "tools/plain_rules" / f"{name}.py")
            key = hashlib.sha1((key + files).encode()).hexdigest()[:12]
            found = sorted(late.glob(f"{label}.*.pickle"))
            if len(found) != 1:
                raise SystemExit(f"--kept: {len(found)} files of {label} in {late}")
            if found[0].name != f"{label}.{key}.pickle":
                stale.append(label)
            kept = pickle.loads(found[0].read_bytes())
            if name == "native":    # (run again: the check needs what its rules by hand were given)
                before = pickle.loads(sorted(late.glob("scratch.*.pickle"))[0].read_bytes())
                vars(parts).update(before[2])
                vars(pointers).update(before[4])
                texts, prototypes = run(before[0], before[1], parts, before[3], [name], rules)
                if texts != kept[0]:
                    stale.append("native (what it writes now is what was compared)")
            else:
                texts, prototypes = kept[:2]
            left.clear()
            left.update(texts)
        return texts, prototypes
    run = plainer.plainer_texts
    plainer.plainer_texts = passes
    watch_stages(stages)
    konami.by_record(texts, prototypes, parts, opened)
    return stale, taken, left


def fingerprint(texts):
    """One number for a program's C, whatever the order of its functions."""
    return hashlib.sha1("\0".join(sorted(texts.values())).encode("utf-8")).hexdigest()[:12]


def functions_in(text):
    """(name, its C on one line) of each function written in 'text'."""
    text = unwrapped(text)
    for found in DEFINITION.finditer(text):
        yield found[1], " ".join(text[found.start():text.find("\n}", found.end()) + 2].split())


def written_as_left(c_dir, texts):
    """Whether the C in 'c_dir' has each function as the last pass left it: (problems, how many it left, how many the
    C has besides, which something else writes)."""
    left = dict(one for text in texts.values() for one in functions_in(text))
    written = dict(one for path in sorted(c_dir.rglob("*.c")) for one in functions_in(path.read_text(encoding="utf-8")))
    problems = [f"C: {name}: not in {c_dir.name}" for name in sorted(left.keys() - written.keys())]
    problems += [f"C: {name}: not as the last pass left it" for name in sorted(left.keys() & written.keys())
                 if left[name] != written[name]]
    return problems, len(left), len(written.keys() - left.keys())


def peak_memory():
    """The most memory this process has held, in GB (0 where it is not told)."""
    if sys.platform != "win32":
        return 0.0
    import ctypes
    from ctypes import wintypes

    class Counters(ctypes.Structure):
        _fields_ = [("size", wintypes.DWORD), ("faults", wintypes.DWORD), *((name, ctypes.c_size_t) for name in (
            "peak", "working", "paged_peak", "paged", "nonpaged_peak", "nonpaged", "pagefile", "pagefile_peak"))]
    process = ctypes.windll.kernel32.GetCurrentProcess
    process.restype = wintypes.HANDLE
    ask = ctypes.windll.psapi.GetProcessMemoryInfo
    ask.argtypes = [wintypes.HANDLE, ctypes.POINTER(Counters), wintypes.DWORD]
    counters = Counters()
    ask(process(), ctypes.byref(counters), ctypes.sizeof(counters))
    return counters.peak / 2 ** 30


def list_changes(stages, path):
    """Every function whose control flow or calls a stage changes, and how; first why some stages may."""
    head = [f"{stage} may change the flow: {why}" for stage, why in MAY_CHANGE_FLOW.items()]
    path.write_text("\n".join([*head, "", *(f"{stage}: {name}: {what}" for stage, name, what in stages.changes), ""]),
                    encoding="utf-8")


def report_stages(stages):
    print(f"stages:  {len(stages.lines)} after the writer, {len(stages.problems)} problems, {stages.unread} texts not read")
    for line in stages.lines:
        print("  " + line)
    for problem in stages.problems:
        print("  " + problem)
    if stages.by_step:
        print(f"         {len(stages.by_step)} more are a rewrite of the pass's own, followed here: a request called by "
              "its name, a result asked for only where one is read, a counted loop")
        for found in stages.by_step:
            print("  " + found)
    if stages.by_hand:
        print(f"         {len(stages.by_hand)} more are what a rule of the profile written for the function does, and only "
              "that: nothing here says the rule is right")
        for found in stages.by_hand:
            print("  " + found)


# ---- the check ----

class Blocks:
    """A function's blocks before structure.py changed them: kept on the function, and the same for its copies."""

    def __init__(self, function):
        self.code = graph_code(function)

    def __deepcopy__(self, memo):
        return self


def blocks_of(function):
    if not hasattr(function, BUILT):
        setattr(function, BUILT, Blocks(function))
    return getattr(function, BUILT).code


def remember_blocks():
    """Makes structure.py's functions that change a function's blocks note them first."""
    for name in CHANGING:
        def noting(function, *args, original=getattr(tree_nodes, name), **options):
            blocks_of(function)
            return original(function, *args, **options)
        setattr(tree_nodes, name, noting)
    redispatch = tree_nodes.redispatch_states

    def redispatching(function, notes, read, apply=True):
        # (it sends a jump back to a switch because of the number stored there: not something these walks can
        # tell, so where it changes a function the blocks as it leaves them are the ones compared)
        found = redispatch(function, notes, read, apply)
        if apply and found:
            setattr(function, BUILT, Blocks(function))
            redispatching.changed += found
        return found
    redispatching.changed = 0
    tree_nodes.redispatch_states = redispatching
    return redispatching


class Enough(Exception):
    """--decompiled: what was to be checked has been; records.py's step is not run."""


def run_parts(out, root, late, c_dir):
    """--all: the check in three processes at once, and what they found together."""
    out.mkdir(parents=True, exist_ok=True)
    parts = {"sound": [out / "sound", "--sound", "--list", out / "sound_changes.txt"],
             "main": [out / "main", "--decompiled", "--list", out / "main_changes.txt"],
             "passes": ["--kept", root, "--late", late, "--list", out / "passes_changes.txt",
                        *(["--c", c_dir] if c_dir else [])]}
    started, running = time.time(), {}
    # (each part through the game's own tools/ script, where there is one: it says where the game's profile is)
    script = Path(__file__).resolve()
    wrapper = script.parent.parent / script.name
    script = wrapper if wrapper.exists() else script
    for name, arguments in parts.items():
        (out / f"{name}.json").unlink(missing_ok=True)
        with (out / f"{name}.log").open("w") as log:
            running[name] = subprocess.Popen(
                [sys.executable, "-u", str(script), *map(str, arguments),
                 "--summary", str(out / f"{name}.json")], stdout=log, stderr=subprocess.STDOUT)
    codes = {name: process.wait() for name, process in running.items()}
    found, failed = {}, []
    for name in parts:
        file = out / f"{name}.json"
        if not file.exists():
            failed.append(f"{name}: did not finish (exit {codes[name]}), see {out / f'{name}.log'}")
            continue
        found[name] = said = json.loads(file.read_text(encoding="utf-8"))
        counts = f"{said['functions']} functions, {said['trees']} trees, " if said["trees"] else ""
        print(f"{name:7} {counts}{len(said['problems'])} problems, {said['by_hand']} changes by hand, "
              f"{said['by_step']} followed; {said['seconds']:.0f} s, {said['peak']:.1f} GB")
        failed += [f"{name}: {one}" for one in said["problems"]]
    if "main" in found and "passes" in found and found["main"]["taken"] != found["passes"]["taken"]:
        failed.append("passes: build/kept/last.pickle is not what this code decompiles: its passes are of another C")
    if c_dir and "main" in found:
        report_c((root / c_dir).resolve(), set(found["main"]["names"]))
    for one in failed:
        print("  " + one)
    total = sum(len(said["problems"]) for said in found.values())
    print(f"all:    {sum(said['functions'] for said in found.values())} functions, "
          f"{sum(said['trees'] for said in found.values())} trees, {total} problems, "
          f"{sum(said['by_hand'] for said in found.values())} changes by hand, "
          f"{sum(said['by_step'] for said in found.values())} followed; {time.time() - started:.0f} s; "
          f"{'FAILED' if failed or any(codes.values()) else 'passed'}; the logs are in {out}")
    return 1 if failed or any(codes.values()) else 0


def main():
    arguments = sys.argv[1:]
    if not arguments:
        raise SystemExit(__doc__)

    def value(flag, default=None):
        return arguments[arguments.index(flag) + 1] if flag in arguments else default

    started = time.time()

    def summary(**found):
        if "--summary" in arguments:
            found = {"functions": 0, "trees": 0, "names": [], "taken": None, **found,
                     "seconds": time.time() - started, "peak": peak_memory()}
            Path(value("--summary")).write_text(json.dumps(found), encoding="utf-8")

    if "--all" in arguments:
        root = Path(value("--kept", ROOT)).resolve()
        return run_parts(Path(value("--all")).resolve(), root, value("--late", "build/late"), value("--c"))
    if arguments[0] == "--kept":
        root = Path(arguments[1]).resolve()
        stages = Stages()
        stale, taken, left = kept_stages(root, (root / value("--late", "build/late")).resolve(), stages)
        report_stages(stages)
        if "--list" in arguments:
            list_changes(stages, Path(value("--list")))
        problems = list(stages.problems) + [f"{stages.unread} texts not read"] * bool(stages.unread)
        if stale:
            problems.append(f"kept: NOT what the code would write now: {', '.join(stale)}")
            print(problems[-1])
        if "--c" in arguments:
            found, many, besides = written_as_left((root / value("--c")).resolve(), left)
            print(f"C:       the last pass left {many} functions; {len(found)} of them are not so in {value('--c')}, "
                  f"which has {besides} more that something else writes")
            for one in found:
                print("  " + one)
            problems += found
        summary(problems=problems, by_hand=len(stages.by_hand), by_step=len(stages.by_step), taken=taken)
        return 1 if problems else 0
    out_dir = Path(arguments[0])
    keep = Path(arguments[arguments.index("--keep") + 1]) if "--keep" in arguments else None
    checked, problems, skipped, kept = collections.Counter(), [], [], []
    walked = collections.Counter()
    original = tree_nodes.structure
    redispatching = remember_blocks()
    latest = []    # the tree the writer is printing

    def checking(function, control_name=None, *ways):
        # (every way the decompiler tries is checked: the other copies, loops going on where their ways meet)
        before = blocks_of(function)
        if keep is not None:
            kept.append(pickle.dumps((function, control_name is not None, ways)))
        tree, labels = original(function, control_name, *ways)
        if control_name is not None:
            latest.append(tree)
        checked[function.name] += 1
        started = time.time()
        try:
            found = compare(before, tree_code(tree), walked)
        except TooMany:
            skipped.append(f"{function.name}: more than {OUTCOMES} combinations of conditions between two statements")
        except Exception as error:    # (a run takes long: the others are still checked, and this one fails it)
            skipped.append(f"{function.name}: the check failed: {error!r}")
        else:
            if found:
                problems.append(f"{function.name}: {found}")
        walked["seconds"] += time.time() - started
        left = [node for node in gotos.walk(tree) if isinstance(node, tree_nodes.Goto)]
        if left and control_name is not None:    # (a way only tried may leave gotos: the C does not take it)
            problems.append(f"{function.name}: {len(left)} gotos left")
        return tree, labels
    tree_nodes.structure = checking
    write = emit.FunctionWriter.write
    printed, shapes = set(), {}

    def writing(writer):
        fresh = writer.written is None
        latest.clear()
        text = write(writer)
        if fresh and latest:    # (written again, only the last steps run, on the same tree)
            printed.add(writer.function.name)
            try:
                found = shape_differs(text, latest[-1], getattr(writer.emitter, "read32", None))
            except Exception as error:
                found = f"not read: {error!r}"
            if found:
                shapes[writer.function.name] = found
        return text
    emit.FunctionWriter.write = writing
    stages = Stages()
    watch_stages(stages)
    sys.setrecursionlimit(20000)
    early, taken = "--decompiled" in arguments, []
    if early:
        from konami_cpu import decompile as konami

        def enough(texts, *ignored):
            taken.append(fingerprint(texts))
            raise Enough
        konami.by_record = enough
    if "--sound" in arguments:
        import decompile_sound
        sys.argv = ["decompile_sound.py", "--out", str(out_dir)]
        decompile_sound.main()
    else:
        import decompile
        sys.argv = ["decompile.py", "--out", str(out_dir)]
        try:
            decompile.main()
        except Enough:
            pass
    if keep is not None:
        keep.write_bytes(pickle.dumps(kept))
    if early and not taken:
        skipped.append("--decompiled: the run never came to records.py's step")
    report(None if early else out_dir, checked, problems, skipped, walked, redispatching.changed)
    print(f"writer:  {len(printed)} functions' C read back; {len(shapes)} whose shape is not their tree's")
    for name, found in sorted(shapes.items())[:60]:
        print(f"  {name}: {found}")
    report_stages(stages)
    if "--list" in arguments:
        list_changes(stages, Path(value("--list")))
    every = [*problems, *skipped, *(f"writer: {name}: {found}" for name, found in sorted(shapes.items())),
             *stages.problems, *([f"{stages.unread} texts not read"] * bool(stages.unread))]
    summary(functions=len(checked), trees=sum(checked.values()), names=sorted(checked), problems=every,
            by_hand=len(stages.by_hand), by_step=len(stages.by_step), taken=taken[0] if taken else None)
    return 1 if every else 0


def report(out_dir, checked, problems, skipped, walked, redispatched):
    print(f"{len(checked)} functions checked, in {sum(checked.values())} trees; {len(problems)} problems")
    print(f"walked:  {walked['places']} pairs of places, {walked['ways']} steps between statements, "
          f"{walked['seconds']:.0f} s")
    for what in ("blocks", "tree"):
        print(f"         {walked[f'statements in the {what} run']} of {walked[f'statements in the {what}']} "
              f"statements in the {what} run")
    if redispatched:
        print(f"         {redispatched} jumps sent back to a switch (redispatch_states) are not checked")
    if out_dir is not None:
        report_c(out_dir, checked)
    for problem in problems + skipped:
        print("  " + problem)


def report_c(out_dir, checked):
    # the functions of the C no tree was made for: written by something else (table.c's wrappers, what a last pass
    # or the board's writes), so nothing here says anything of their control flow
    defined = {}
    for path in sorted(Path(out_dir).rglob("*.c")):
        for name in DEFINITION.findall(unwrapped(path.read_text(encoding="utf-8"))):
            defined.setdefault(name, path.relative_to(out_dir).as_posix())
    other = sorted(name for name in defined if name not in checked)
    print(f"C:       {len(defined)} functions in {out_dir}, {len(other)} of them with no tree of their own")
    where = collections.Counter(defined[name] for name in other)
    for path, count in where.most_common():
        names = [name for name in other if defined[name] == path]
        print(f"         {count:4}  {path}: {', '.join(names[:6])}{' ...' if count > 6 else ''}")


if __name__ == "__main__":
    sys.exit(main())
