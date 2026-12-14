"""
Name:        handed_back.py
Description: checks that the C keeps what each call hands back and something reads: the data flow's account of
             every call and tail call against the text of the C
Version:     0.2.0
Created:     29-11-2026
Modified:    10-12-2026
Author:      Sebastian Toyos

A result the C drops is a fault no structure test sees, and that only a run that reads it shows (a tail call's
returned register, a global variable in the function that makes the jump and a local of the one it goes to: Sonic
Pocket Adventure's text position, with the menu's lines all written one over another).

What has to be kept comes from the functions as the writer gets them and the data flow: for every call and tail
call of one known function or of several, each value the C function hands back (its signature), where the caller's
liveness, worked out again here and not the one the writer reads, has a part of it that the callee may write live
once the call is back (a part it never writes is in the caller's variable already). For a
tail call, that is what is live where the function ends: its own results, and the registers that are global
variables in it and the code that runs next may read. What is kept comes from the text alone: the value assigned,
returned or used in an expression, or the variable a result pointer is given. A register that is a global variable
in the caller has to go to that variable. And no register something reads there is a global variable in the callee
and a local in the caller, where the callee's write would never reach it.

The text does not say which of a function's calls of the same callee a line is (blocks are joined and copied on the
way). Where some of them have to keep a value and others do not, and the text does both: where it has as many calls
as the function does, it has to keep the value after as many as read it (where it has more or fewer, copies or ways
left out, it is 'by lines alone'); and each call that has to keep it is asked for on its own, the line the
function's writer gives for that statement ('writers', after every function is written), read as the text is. Which
of the lines of the text keeps it is not known: one that keeps it where nothing reads it can hide one that drops
it. With no writers they are counted and listed ('undecided'), to be read by hand. Calls
the text has none of (code nothing reaches) are counted too. A call through a memory slot hands nothing back but the
context's global variables.

And the other end of it: what a function hands back itself. At each way out of it, the writer's lines for that end
have to copy back, through its pointer, every result that something on the way there may have written (worked out
here, forwards over the blocks: an assignment, or a call that hands it back; after a tail call, all of them), but a
register the function never writes; and they have to return a value where the function returns one. A tail call's
own line that returns the callee's value copies nothing back: right only where the function has no other result.
The text has to name each result pointer whose value may have changed at some way out (none, where the function
never comes back). What the passes over the text do with the copies (emit.py's forward_results, handed_on) is not followed beyond that.
A function written another way (decompile.ways_out_joined: all its ways back going on to one end) is checked as it is
written: its writer is asked for its calls by the way's own statements (the writer's 'twins'), and its ways out are
the way's own ends, with what may be written before each worked out on the way. The original's ends would ask the
writer for nodes it does not have, and see a copy back that the way's one end leaves out as one that is there.
"""
import re
from collections import Counter, defaultdict

from v60 import ir

from . import cleanup
from . import signatures

# the functions a tail call goes on to that the game's writer writes as something of its own, with no call of them (a
# restart: the runtime goes back to where the program started, and runs it again, so nothing comes back from there).
# Such a way out has no line and copies nothing back; handed_in.py checks that what the function needs there is in
# the global variables. Empty by default: every tail call has its line
UNWRITTEN_TAIL_CALLS = frozenset()


class Ways:
    """A function with each branch whose two ways go to the same place (over blocks that only go on) as a jump there:
    the C has no test for it, so nothing reads its condition (a jump to the next instruction, JR NC,next). One
    whose condition reads memory is left as it is. The statements and the other ends are the function's own."""

    def __init__(self, function):
        self.entry = function.entry
        self.blocks = {}
        for label, block in function.blocks.items():
            end = block.end
            if isinstance(end, ir.Branch) and not any(isinstance(node, ir.Load) for node in ir.walk(end.condition)) \
                    and self.place(function, end.target) == self.place(function, end.otherwise):
                block = type(block)(block.label, block.statements, ir.Goto(end.target), block.addresses)
            self.blocks[label] = block

    @staticmethod
    def place(function, label):
        seen = set()
        while label not in seen and not function.blocks[label].statements \
                and isinstance(function.blocks[label].end, ir.Goto):
            seen.add(label)
            label = function.blocks[label].end.target
        return label


def live_after_calls(flow, function, results):
    """[(call or tail call, the variables live once it is back)] of a function of C results 'results'."""
    entry = function.entry
    flow.functions[entry] = Ways(function)
    try:
        return live_after(flow, function, results)
    finally:
        flow.functions[entry] = function


def live_after(flow, function, results):
    entry = function.entry
    written = flow.summaries[entry].writes
    exit_live = {variable for variable in written if (variable[0], variable[1]) in results}
    exit_live |= cleanup.context_live(flow, entry, signatures.CONTEXT)
    found = list(flow.liveness(entry, record_calls=True, exit_live=frozenset(exit_live))[1])
    found += [(block.end, exit_live) for block in function.blocks.values() if isinstance(block.end, ir.TailCall)]
    return found


def targets_of(flow, call):
    if isinstance(call, ir.TailCall):
        return [(call.target, call.entry)]
    return [(target, None) for target in flow.call_targets(call)]


def split_arguments(text, start):
    """(the arguments of the call whose "(" is just before 'start', the place after its ")")."""
    arguments, depth, first, at = [], 0, start, start
    while True:
        char = text[at]
        if char in "([":
            depth += 1
        elif char in ")]":
            if depth == 0:
                arguments.append(text[first:at].strip())
                return [argument for argument in arguments if argument], at + 1
            depth -= 1
        elif char == "," and depth == 0:
            arguments.append(text[first:at].strip())
            first = at + 1
        at += 1


def calls_in(text, name):
    """[(what is done with the value: None dropped, "" used in an expression or returned, or the variable it is
    assigned to; the arguments)] of each call of 'name' in the body of a function's C."""
    found = []
    for line in text[text.index("\n{"):].split("\n"):
        if re.match(r"\s*(?:/\*|//)", line):
            continue
        for match in re.finditer(rf"(?<![\w.>]){re.escape(name)}\(", line):
            arguments, after = split_arguments(line, match.end())
            before = line[:match.start()].strip()
            assigned = re.fullmatch(r"([\w.>\[\]*()-]+) =", before)
            if before == "" and line[after:].strip() == ";":
                found.append((None, arguments))
            elif assigned and line[after:].strip() == ";":
                found.append((assigned.group(1), arguments))
            else:
                found.append(("", arguments))
    return found


def own_node(writer, node):
    """'node' of a function as the checks have it, in the way 'writer' writes it: the same, but for a writer of
    another way of writing the function (decompile.ways_out_joined: its 'twins')."""
    twins = getattr(writer, "twins", None)
    return twins.get(id(node), node) if twins else node


def written_before_ends(flow, function, found, resolve):
    """{id of a block end: the values something on a way to it may have written}: forwards over the blocks."""
    blocks = function.blocks

    def written(block):
        values = set()
        for statement in block.statements:
            if isinstance(statement, ir.SetReg):
                values.add(("r", statement.index))
            elif isinstance(statement, ir.SetFlag):
                values.add(("f", statement.name))
            elif isinstance(statement, ir.Call) and statement.slot is None:
                for target, way in targets_of(flow, statement):
                    target = resolve(target, way)[0]
                    values |= found[target].results if target in found else set()
            elif isinstance(statement, ir.Effect):
                values |= {(variable[0], variable[1]) for variable in flow.statement_writes(statement)}
        return values
    own = {label: written(block) for label, block in blocks.items()}
    before = {function.entry: set()}
    pending = [function.entry]
    while pending:
        label = pending.pop()
        after = before[label] | own[label]
        for successor in blocks[label].successors():
            if successor not in before or not after <= before[successor]:
                before[successor] = before.get(successor, set()) | after
                pending.append(successor)
    return {id(block.end): before[label] | own[label] for label, block in blocks.items() if label in before}


class Check:
    """The check of a program's C: 'emitter' gives each function's C signature (returned, by_pointer, resolve),
    'found' the signatures. It is made before the functions are written (structure.py joins and copies their
    blocks), and run() once they all are, with 'texts', the C of each function by its entry, and 'writers', their
    writers."""

    def __init__(self, built, flow, found, emitter):
        self.built, self.flow, self.found, self.emitter = built, flow, found, emitter
        # a register a target writes and does not hand back has no passes, and the liveness would take such a call to
        # read all that the target reads (a value not handed back yet): nothing the C's caller reads, so for this check
        # it reads only what it reads anyway
        solved = flow.part_passes
        flow.part_passes = {**{(target, variable): summary.base for target, summary in flow.summaries.items()
                               if target in found for variable in summary.writes
                               if variable[0] == "r" and variable[1] not in signatures.CONTEXT
                               and (variable[0], variable[1]) not in found[target].results
                               and (variable[0], variable[1]) not in summary.passes}, **solved}
        try:
            self.after = {entry: live_after_calls(flow, function, found[entry].results)
                          for entry, function in built.items()}
        finally:
            flow.part_passes = solved
        self.before_ends = {entry: written_before_ends(flow, function, found, emitter.resolve)
                            for entry, function in built.items()}
        # the ends of each function, as they are before structure.py goes over its blocks
        self.ends = {entry: [block.end for block in function.blocks.values()
                             if isinstance(block.end, (ir.Return, ir.TailCall)) and id(block.end) in self.before_ends[entry]]
                     for entry, function in built.items()}
        self.texts, self.writers = {}, {}
        self.counts = Counter()
        self.faults = []
        self.undecided = []

    def is_global(self, entry, value):
        return value[0] == "r" and value[1] in signatures.CONTEXT and value[1] not in signatures.own_scratch(entry)

    def run(self, texts, writers=None):
        self.texts, self.writers = texts, writers or {}
        for entry in self.built:
            if entry in self.texts:
                self.own_way(entry)
                self.function(entry)
                self.own_results(entry)
        return self

    def own_way(self, entry):
        """Where the writer writes another way of writing the function than the one the check was given
        (decompile.ways_out_joined: all its ways back going on to one end), the ways out are that way's own ends, and
        what may be written before each is worked out on it: the original's ends are no ends of what is written."""
        writer = self.writers.get(entry)
        if writer is None or not getattr(writer, "twins", None) or writer.function is self.built[entry]:
            return
        self.counts["functions written another way"] += 1
        self.before_ends[entry] = written_before_ends(self.flow, writer.function, self.found, self.emitter.resolve)
        self.ends[entry] = [block.end for block in writer.function.blocks.values()
                            if isinstance(block.end, (ir.Return, ir.TailCall)) and id(block.end) in self.before_ends[entry]]

    def own_results(self, entry):
        """What the function hands back itself, at each of its ways out."""
        pointers, returned = self.emitter.by_pointer(entry), self.emitter.returned(entry)
        body = self.texts[entry][self.texts[entry].index("\n{"):]
        for value in pointers:
            if any(self.changed(entry, end, value) for end in self.ends[entry]) \
                    and not re.search(rf"(?<![\w.>])p_{self.emitter.param_name(entry, value)}\b", body):
                self.fault(entry, entry, value, "its C never names the pointer it hands it back through")
        writer = self.writers.get(entry)
        if writer is None or not (pointers or returned is not None):
            return
        for end in self.ends[entry]:
            self.counts["ways out"] += 1
            if isinstance(end, ir.TailCall) and end.target in UNWRITTEN_TAIL_CALLS:
                self.counts["ways out that never come back"] += 1
                continue
            lines = [line.strip() for line in writer.ending(end)]
            last = lines[-1] if lines else ""
            if (returned is not None) != bool(re.match(r"return .", last)):
                self.fault(entry, entry, returned or pointers[0], f"a way out whose last line is {last!r}")
            for value in pointers:
                name = self.emitter.param_name(entry, value)
                if any(re.match(rf"\*p_{name} = ", line) for line in lines) or not self.may_write(entry, value):
                    self.counts["results copied back or never written"] += 1
                elif isinstance(end, ir.Return) and value not in self.before_ends[entry][id(end)]:
                    self.counts["results as they came in"] += 1
                else:
                    where = self.emitter.names[self.emitter.resolve(end.target, end.entry)[0]] \
                        if isinstance(end, ir.TailCall) else "its return"
                    self.fault(entry, entry, value, f"not copied back on a way out ({where})")

    def changed(self, entry, end, value):
        """Whether 'value' may not be as it came in where the function ends at 'end': something on the way there may
        have written it, or the function a tail call goes on in hands it back. A way out that never comes back
        (UNWRITTEN_TAIL_CALLS) hands nothing back, as in own_results' second loop."""
        if isinstance(end, ir.TailCall) and end.target in UNWRITTEN_TAIL_CALLS:
            return False
        if value in self.before_ends[entry][id(end)]:
            return True
        if not isinstance(end, ir.TailCall):
            return False
        target = self.emitter.resolve(end.target, end.entry)[0]
        return target in self.found and value in self.found[target].results

    def may_write(self, entry, value):
        return any((variable[0], variable[1]) == value for variable in self.flow.summaries[entry].writes)

    def function(self, entry):
        # callee -> value -> whether it is live after each call of it, and the call
        sites = defaultdict(lambda: defaultdict(list))
        for call, live in self.after[entry]:
            if getattr(call, "slot", None) is not None:
                continue
            for target, way in targets_of(self.flow, call):
                target = self.emitter.resolve(target, way)[0]
                if target not in self.found:
                    continue
                self.counts["calls"] += 1
                kept = {(variable[0], variable[1]) for variable in live & self.flow.summaries[target].writes}
                for value in self.found[target].results:
                    sites[target][value].append((value in kept, call))
                # what the callee writes as a global variable and the caller has as a local of its own
                for variable in self.flow.summaries[target].writes & set(live):
                    value = (variable[0], variable[1])
                    if self.is_global(target, value) and not self.is_global(entry, value):
                        self.fault(entry, target, value, "a global variable in the callee and a local here")
        for target, values in sites.items():
            written = calls_in(self.texts[entry], self.emitter.names[target])
            if not written:
                self.counts["calls with no text"] += max(len(found) for found in values.values())
                continue
            returned, pointers = self.emitter.returned(target), self.emitter.by_pointer(target)
            for value, places in values.items():
                live = [read for read, _ in places]
                self.counts["results"] += 1
                if not any(live):
                    self.counts["results nothing reads"] += 1
                    continue
                if value != returned and value not in pointers:
                    self.fault(entry, target, value, "its C function does not hand it back")
                    continue
                kept = [self.keeps(entry, value, found, returned, pointers) for found in written]
                if all(kept):
                    self.counts["results kept"] += 1
                elif all(live) or not any(kept):
                    self.fault(entry, target, value, f"read after {sum(live)} of {len(live)} calls, kept by "
                                                     f"{sum(kept)} of {len(kept)} in the C")
                elif len(written) == len(places) and sum(kept) < sum(live):
                    self.fault(entry, target, value, f"read after {sum(live)} of {len(live)} calls, kept by "
                                                     f"{sum(kept)} of {len(kept)} in the C")
                elif entry in self.writers:
                    dropped = sum(not self.writer_keeps(entry, target, value, call, returned, pointers)
                                  for read, call in places if read)
                    if dropped:
                        self.fault(entry, target, value, f"read after {sum(live)} of {len(live)} calls, and the "
                                                         f"writer's line for {dropped} of those drops it")
                    else:
                        if len(written) != len(places):
                            self.counts["by lines alone"] += 1
                        self.counts["results kept"] += 1
                        self.counts["of those by each call's own line"] += 1
                else:
                    self.counts["results undecided"] += 1
                    self.undecided.append((entry, target, value, sum(live), len(live), sum(kept), len(kept)))

    def keeps(self, entry, value, found, returned, pointers):
        """Whether a call as the C has it (calls_in) keeps 'value'."""
        where, arguments = found
        if value == returned:
            return self.keeps_returned(entry, value, where)
        place = pointers.index(value) - len(pointers)
        return len(arguments) >= -place and self.keeps_pointer(entry, value, arguments[place])

    def writer_keeps(self, entry, target, value, call, returned, pointers):
        """The same of the line the function's writer gives for one call."""
        writer = self.writers[entry]
        call = own_node(writer, call)    # (in the way the writer writes: a jump on into a function may be a call there)
        writer.current = call
        lines = writer.ending(call) if isinstance(call, ir.TailCall) else writer.call(call)
        found = calls_in("\n{\n" + "\n".join(lines), self.emitter.names[target])
        return bool(found) and all(self.keeps(entry, value, one, returned, pointers) for one in found)

    def keeps_returned(self, entry, value, where):
        if where is None:
            return False
        return not self.is_global(entry, value) or where == self.emitter.context_name(value[1])

    def keeps_pointer(self, entry, value, argument):
        if self.is_global(entry, value):
            return argument == f"&{self.emitter.context_name(value[1])}"
        return re.fullmatch(r"&?ignored(?:8|16)?(?:_\d+)?", argument) is None

    def fault(self, entry, target, value, why):
        self.counts["faults"] += 1
        self.faults.append((entry, target, value, why))

    def describe(self, entry, target, value):
        name = self.emitter.context_name(value[1]) if self.is_global(entry, value) else value[1]
        return f"{self.emitter.names[entry]} -> {self.emitter.names[target]}: {name}"

    def report(self, most=40):
        """The lines that say what was found."""
        lines = ["handed back: " + ", ".join(f"{self.counts[kind]} {kind}" for kind in (
            "calls", "calls with no text", "results", "results nothing reads", "results kept",
            "of those by each call's own line", "by lines alone", "results undecided", "ways out",
            "results copied back or never written", "results as they came in", "faults"))]
        if self.counts["functions written another way"]:
            lines[0] += f", {self.counts['functions written another way']} functions written another way"
        lines += [f"  fault: {self.describe(entry, target, value)}: {why}"
                  for entry, target, value, why in self.faults[:most]]
        lines += [f"  undecided: {self.describe(entry, target, value)}: read after {live} of {sites} calls, kept by "
                  f"{kept} of {written} in the C"
                  for entry, target, value, live, sites, kept, written in self.undecided[:most]]
        return lines
