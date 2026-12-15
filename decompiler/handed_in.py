"""
Name:        handed_in.py
Description: checks that the C gives each call what the function it calls needs: the bits it needs of each register
             and flag, worked out from the code before any cleaning, against the cleaned code and the text of the C
Version:     0.2.0
Created:     30-11-2026
Modified:    10-12-2026
Author:      Sebastian Toyos

handed_back.py checks what a call gives back. This is the other half, and shares nothing with it but the reading of
the calls in the text. A register that a signature leaves out, a variable that still holds the 0 it starts with, an
argument that is too narrow: the function gets another value, and only a run that depends on it shows it.

What each function needs is needs.py's: bit by bit, through its calls, from the code as it was before the cleaning. It
uses neither the signatures nor dataflow.py's summaries. A bit that nothing depends on needs no argument (a register
that a callee only hands on to one that replaces it).

1. From the code to the cleaned code (sameblocks.py): block by block, on many values, each call gets the same value
   in the bits it needs, and everything those values go through is the same. Not proved: tried.
2. The way in. Each bit that the cleaned function needs where it starts comes to it in its C: in a parameter as wide
   as that, in the variable that the text sets from its pointer (or that is the pointer's own: the writer's
   'forwarded'; or left in the caller's variable, where the function needs it only to hand it back and its text has
   no variable for it), or in a global variable. Only a function that nothing from outside gets to (5) is left out,
   with what its calls need. They are counted, and the report names the ones whose C does not take all they need: if
   the analysis missed what calls one of them, this does not say so.
3. The calls, tail calls and calls with several targets. For each register and flag that the call needs, for what is
   live after it:
   - the callee's C takes it: by value, by pointer, or as a global variable, which it has to be in the caller too;
   - the definitions that reach the call are worked out again here, going by what the C hands back. They all have to
     be one variable, the global one where the callee has the global. Where what the function started with is one of
     them, that is the variable of its way in;
   - the line the writer gives for that call has that variable in that argument, and nothing else. The variable, the
     cast and the parameter are as wide as the highest bit it needs;
   - an interrupt's effect and a call through a memory slot read every register that is a global variable: the
     definitions that reach them have to be the global variables.
4. The text. The function's calls in its final C have the arguments that the writer gives for them (the names that
   write() changed afterwards, followed: forward_results, handed_on, renumbered). Where there are as many as the
   function has, each one as many times. Where blocks were joined or copied, the same arguments, however many
   times: there, a call that has another call's arguments is not seen, and they are counted ('by kinds alone').
   A function written another way (decompile.ways_out_joined) is asked for by the way's own statements (handed_back's
   own_node): the call of a jump on into a function that the way makes a call is that call's line.
5. From outside: what the runtime calls (the code table, the interrupts' handlers, the entry) needs nothing but what
   it is given there (outside()).
6. The ways out (WAY_OUT): at each return of a function, what is live there of a scratch context register that is a
   global variable in it (needs.py's ends: what the next object's routine may read after an object's routine, what a
   caller needs after it) has to be in the global variable: each definition that reaches the return, as the C names
   it. variables.py makes locals of the webs that cross nothing; one taken for such a web there is lost.
A need that the code alone cannot show not to matter, and reading it does, is 'settled' in the program's settings
(needs.py), where it starts, with its reason: the report says how many there are, and one out of date is a fault.

It does not see: what the C does with the argument in the callee, the expressions of the text other than a call's
arguments, the order of the lines, or the lift (and what was done to the code before the copy in Original).

How to use it: Original(functions, flow) once the analysis is done, before anything is cleaned; Check(...) once
everything is cleaned, before the writers' write() (structure.py goes over the blocks); then outside(), run() and
report(), and the generation has to stop at any fault.
"""
import copy
import re
from collections import Counter, defaultdict

from v60 import ir

from . import dataflow
from . import needs
from . import sameblocks
from . import signatures
from . import handed_back
from .handed_back import calls_in, own_node
from .needs import FULL, Space, register_bits, width

# the ways out: what is live where a function ends, of the scratch context registers that are global variables in it,
# has to be in the global variable in its C (way_out). Off by default, for no check
WAY_OUT = False

TYPE = r"(?:(?:const )?(?:u?int(?:8|16|32|64)_t|bool|struct \w+ \*))"
WORD = re.compile(r"[A-Za-z_]\w*")
NO_VARIABLE = re.compile(r"u?int(?:8|16|32|64)_t|bool|true|false|NULL|struct|const|address_of|[A-Z]\w*")


class Original:
    """The program's functions before any cleaning (their statements copied: the cleaning changes them in place), what
    they need (Needs) and what is live where each ends."""

    def __init__(self, functions, flow, read=None, settled=None):
        copies = {}
        for entry, function in functions.items():
            kept = copies[entry] = copy.copy(function)
            kept.blocks = {}
            for label, block in function.blocks.items():
                other = kept.blocks[label] = copy.copy(block)
                other.statements = [copy.copy(statement) for statement in block.statements]
                other.end = copy.copy(block.end)
        self.functions = copies
        self.needs = needs.Needs(copies, flow, dataflow.INTERRUPT_EFFECTS, read, settled)
        for entry in copies:
            self.needs.ask((entry, 0))
        self.needs.settle()
        self.ends = self.needs.ends()


def bits_of(kind):
    """The width of a C type."""
    found = re.search(r"int(\d+)_t", kind)
    return int(found.group(1)) if found else 1 if "bool" in kind else 32


class Check:
    """'functions' are the cleaned functions, 'found' their signatures, and 'emitter' gives what their C takes and hands
    back (by_value, by_pointer, returned, resolve, param_name, context_name)."""

    def __init__(self, original, functions, found, emitter):
        self.needs = original.needs
        self.functions = functions
        self.found = found
        self.emitter = emitter
        self.counts = Counter()
        self.faults = []
        self.compare = sameblocks.Compare(original.needs, original.ends)
        self.entry_needs, self.sites, self.reaching, self.after = {}, {}, {}, {}
        self.only_back = {}    # entry -> the pointers' values it needs only to hand the same value back
        self.exits = {}        # entry -> what is live where it ends, of what its C hands on (bits)
        self.from_outside = set()
        self.left_out = set()    # the functions nothing gets to whose C does not take something they need
        for entry, function in functions.items():
            self.entry_needs[entry] = self.compare.run(entry, function, self.taken(entry), self.handed(entry))
            exit_live = original.ends[entry] & self.handed(entry) & ~self.needs.code[entry].preserved
            self.exits[entry] = exit_live
            self.sites[entry] = self.sites_of(entry, function, exit_live)
            self.reaching[entry] = self.definitions(entry, function)
            self.only_back[entry] = self.handed_as_it_was(entry, function, exit_live)
        for entry, register, bits in self.needs.unused():
            self.counts["faults"] += 1
            self.faults.append((entry, f"register {register} (bits {bits:X}) is settled, and it does not need it"))
        for entry, label, what, *more in self.compare.faults:
            more = [f"a call of {self.call_name(one)}" if isinstance(one, (ir.Call, ir.TailCall)) else
                    f"{one:X}" if isinstance(one, int) else str(one) for one in more]
            self.fault(entry, f"the cleaned code is not the same at {label:X}" if isinstance(label, int) else
                       f"the cleaned code is not the same at {label}", what, *more)

    # ---- what the C takes and hands back ----

    def is_global(self, entry, register):
        return register in signatures.CONTEXT and register not in signatures.own_scratch(entry)

    def globals_of(self, entry):
        return {("r", register) for register in signatures.CONTEXT if self.is_global(entry, register)}

    def taken(self, entry):
        return set(self.emitter.by_value(entry)) | set(self.emitter.by_pointer(entry)) | self.globals_of(entry)

    def handed(self, entry):
        """What the C hands on of what is live where a function ends, as a set of bits."""
        found = 0
        for _, register in self.globals_of(entry):
            found |= register_bits(register)
        for value in self.emitter.by_pointer(entry):
            found |= 1 << Space.flag(value[1]) if value[0] == "f" else \
                register_bits(value[1], self.emitter.read_mask(entry, value[1])) & self.needs.may[entry]
        returned = self.emitter.returned(entry)
        if returned is not None:
            found |= 1 << Space.flag(returned[1]) if returned[0] == "f" else \
                register_bits(returned[1], self.emitter.read_mask(entry, returned[1]))
        return found

    def callees(self, statement):
        """[(the function a call runs, its way in)] as the C calls it."""
        way = statement.entry if isinstance(statement, ir.TailCall) else None
        found = []
        for target in self.needs.targets_of(statement):
            resolved = self.emitter.resolve(self.needs.real.get(target, target), way)
            if resolved not in found:
                found.append(resolved)
        return found

    def call_name(self, statement):
        names = [self.emitter.names.get(target, f"{target:X}") for target, _ in self.callees(statement)]
        return ", ".join(names) or "a slot"

    def sites_of(self, entry, function, exit_live):
        """[(a call, tail call or effect, the bits it needs)] of the cleaned function."""
        code = needs.Code(function)
        into = self.needs.live(entry, exit_live, code=code)
        found = []
        for label in code.order:
            block = code.blocks[label]
            if isinstance(block.end, ir.TailCall):
                self.after[id(block.end)] = exit_live
                found.append((block.end, self.needs.call_need(block.end, exit_live)))
            live = self.needs.end_back(code, block, into, exit_live, self.needs.need)
            for statement in reversed(block.statements):
                if isinstance(statement, ir.Call) or isinstance(statement, ir.Effect) \
                        and statement.name in self.needs.interrupts:
                    self.after[id(statement)] = live
                    found.append((statement, self.needs.call_need(statement, live)))
                live = self.needs.back(code, statement, live, self.needs.need)
        return found

    def handed_as_it_was(self, entry, function, exit_live):
        """The values that come through a pointer and that a function needs for nothing but to hand each one's own bits
        back: where it leaves them as they were, the caller's variable has them, whether its C copies them or not."""
        found = set()
        for value in self.emitter.by_pointer(entry):
            bits = 1 << Space.flag(value[1]) if value[0] == "f" else register_bits(value[1])
            if not self.entry_needs[entry] & bits:
                continue
            into = self.needs.live(entry, exit_live & ~bits, code=needs.Code(function))
            if not into[function.entry] & bits:
                found.add(value)
        return found

    # ---- the definitions that reach each call, as the C has them ----

    def defined(self, entry, statement):
        """The registers a statement sets in the function's C."""
        if isinstance(statement, ir.SetReg):
            return {statement.index}
        if not isinstance(statement, (ir.Call, ir.Effect)):
            return set()
        found = set()
        if isinstance(statement, ir.Call):
            for target, _ in self.callees(statement):
                values = list(self.emitter.by_pointer(target)) + [self.emitter.returned(target)]
                found |= {value[1] for value in values if value is not None and value[0] == "r"}
        may = self.needs.call_may(statement)
        found |= {register for register in signatures.SCRATCH_CONTEXT
                  if self.is_global(entry, register) and may & register_bits(register)}
        return found

    def definitions(self, entry, function):
        """{id(call, tail call or effect): {register: the definitions that reach it}}: a definition is "entry" or the
        statement that makes it."""
        blocks = function.blocks
        into = {function.entry: {}}    # (a register that is not there: "entry")
        pending = [function.entry]
        start = frozenset(["entry"])
        found = {}
        while pending:
            label = pending.pop()
            block = blocks[label]
            state = dict(into[label])
            for statement in block.statements + [block.end]:
                if isinstance(statement, (ir.Call, ir.TailCall, ir.Effect, ir.Return, ir.InterruptReturn)):
                    found[id(statement)] = dict(state)
                for register in self.defined(entry, statement):
                    state[register] = frozenset([Definition(statement)])
            for successor in block.successors():
                old = into.get(successor)
                if old is None:
                    into[successor] = dict(state)
                    pending.append(successor)
                    continue
                new = {register: old.get(register, start) | state.get(register, start)
                       for register in set(old) | set(state)}
                if new != old:
                    into[successor] = new
                    pending.append(successor)
        return found

    # ---- the check ----

    def run(self, texts, writers):
        """'texts': each function's final C; 'writers': their writers, after write()."""
        self.called = self.reached()
        self.prototypes = {entry: prototype_of(text) for entry, text in texts.items()}
        for entry, text in texts.items():
            self.counts["functions"] += 1
            self.counts["functions nothing gets to"] += entry not in self.called
            writer = writers[entry]
            # (what write() has in the writer is kept as it was: the lines of the calls are asked for again)
            kept = writer.current, set(writer.used), dict(writer.temps), set(writer.not_copied)
            try:
                self.way_in(entry, text, writer)
                self.calls(entry, text, writer)
                if WAY_OUT:
                    self.way_out(entry, writer)
            finally:
                writer.current, writer.used, writer.temps, writer.not_copied = kept

    def way_out(self, entry, writer):
        """What is live where the function ends, of the scratch context registers that are global variables in it (what
        the next object's routine may read after an object's routine, or what a caller needs after it): the definitions
        that reach each way out have to be in the global variable, as the C names them. A local there is lost."""
        for block in self.functions[entry].blocks.values():
            end = block.end
            if not isinstance(end, (ir.Return, ir.InterruptReturn)) or id(end) not in self.reaching[entry]:
                continue
            self.counts["ways out"] += 1
            for register in sorted(signatures.SCRATCH_CONTEXT):
                if not self.is_global(entry, register) or not self.exits[entry] & register_bits(register):
                    continue
                self.counts["global variables live at a way out"] += 1
                name = self.emitter.context_name(register)
                found, _ = self.names_reaching(entry, end, register, writer)
                if found - {name}:
                    self.fault(entry, f"{name}, which is live where it ends, is in", ", ".join(sorted(map(str, found))))

    def reached(self):
        """The functions that something from outside gets to, by calls and tail calls."""
        found, pending = set(), list(self.from_outside)
        while pending:
            entry = pending.pop()
            if entry in found:
                continue
            found.add(entry)
            for block in self.needs.code[entry].blocks.values():
                for statement in block.statements + [block.end]:
                    pending += [target for target, _ in self.callees(statement)]
        return found

    def prototype(self, entry):
        if entry not in self.prototypes:
            self.prototypes[entry] = prototype_of(self.emitter.prototype(entry) + "\n{")
        return self.prototypes[entry]

    def fault(self, entry, *what):
        self.counts["faults"] += 1
        self.faults.append((entry, " ".join(what)))

    @staticmethod
    def value_text(value, mask):
        return f"{value[1]}" if value[0] == "f" else f"register {value[1]} (bits {mask:X})"

    def way_in(self, entry, text, writer):
        for value, mask in Space.describe(self.entry_needs[entry]).items():
            self.counts["values the functions need"] += 1
            if value in self.globals_of(entry):
                continue
            problem = self.supplied(entry, value, mask, text, writer)
            if problem is None:
                continue
            if entry not in self.called:
                self.counts["values needed by functions nothing gets to"] += 1
                self.left_out.add(entry)
                continue
            self.fault(entry, f"needs {self.value_text(value, mask)}:", problem)

    def supplied(self, entry, value, mask, text, writer):
        """Why the C of a function does not get 'mask' of a value from what calls it, or None."""
        name = self.emitter.param_name(entry, value)
        kinds = dict(self.prototypes[entry])
        if name in kinds:
            enough = value[0] == "f" or mask >> bits_of(kinds[name]) == 0
            return None if enough else f"its parameter {name} is {kinds[name]}"
        if f"*p_{name}" not in kinds:
            return "its C does not take it"
        own = value_variable(writer, value)
        if own is not None and own in writer.forwarded:
            return None if re.search(rf"(?<![\w.>])p_{name}\b", text[text.index("\n{"):]) else f"it never uses p_{name}"
        for line in text.split("\n"):
            found = re.fullmatch(rf"\t({TYPE}) ?(\w+) = (?:\((\w+)\))?\*p_{name};", line)
            if found is not None:
                kind, variable, cast = found.groups()
                if variable != final_name(writer, own):
                    return f"the variable it sets from p_{name}, {variable}, is not the one of its way in ({own})"
                narrowest = min(bits_of(kind), bits_of(cast) if cast else 64)
                return None if mask >> narrowest == 0 or value[0] == "f" else f"it takes {narrowest} bits of it"
        if value in self.only_back[entry] and not used(writer, own, text):
            self.counts["values left in the caller's variable"] += 1
            return None
        return f"it does not read p_{name} where it starts"

    def names_reaching(self, entry, statement, register, writer):
        """The variables of the definitions that reach a call, and whether what the function started with is one."""
        definitions = self.reaching[entry][id(statement)].get(register, frozenset(["entry"]))
        found = set()
        for definition in definitions:
            if definition != "entry" and (isinstance(definition.statement, ir.SetReg)
                                          or not self.is_global(entry, register)):
                found.add(writer.vars.def_name(own_node(writer, definition.statement), register))
            elif self.is_global(entry, register):
                # (what was there at the start, or what a call or an interrupt leaves)
                found.add(self.emitter.context_name(register))
            else:
                found.add(writer.vars.entry_name(register))
        return found, "entry" in definitions

    def calls(self, entry, text, writer):
        expected = defaultdict(Counter)
        place = Places(self, entry, writer, text)
        reached = entry in self.called
        for statement, need in self.sites[entry]:
            if id(statement) not in self.reaching[entry]:
                self.counts["calls nothing reaches"] += 1
                continue
            wanted = Space.describe(need)
            if isinstance(statement, ir.Effect) or getattr(statement, "slot", None) is not None:
                self.counts["interrupts and slot calls"] += 1
                for value, mask in wanted.items():
                    if value[0] == "r" and value[1] in signatures.SCRATCH_CONTEXT:
                        self.global_there(entry, statement, value, writer, "an interrupt or a slot's code")
                continue
            if isinstance(statement, ir.TailCall) and statement.target in handed_back.UNWRITTEN_TAIL_CALLS:
                # (no line hands it anything: what it needs has to be in the global variables, as for an interrupt)
                self.counts["tail calls the game writes as its own"] += 1
                for value in wanted if reached else ():
                    name = self.emitter.context_name(value[1]) if value[0] == "r" else None
                    if value[0] != "r" or not self.is_global(entry, value[1]):
                        self.fault(entry, f"its tail call of {self.emitter.names[statement.target]}, which the game "
                                          f"writes as its own, needs {name or value}, and it is no global variable here")
                        continue
                    # (a definition of a global variable is a write of the global itself: it has no name of its own)
                    found, _ = self.names_reaching(entry, statement, value[1], writer)
                    if found - {name, None}:
                        self.fault(entry, f"{name}, which a tail call the game writes as its own needs, is in",
                                   ", ".join(sorted(map(str, found))))
                continue
            # (the writer's own statement, in the way it writes the function: a jump on into a function may be a call)
            written = own_node(writer, statement)
            writer.current = written
            lines = writer.ending(written) if isinstance(written, ir.TailCall) else writer.call(written)
            for target, _ in self.callees(statement):
                self.counts["calls"] += 1
                name = self.emitter.names[target]
                written = calls_in("\n{\n" + "\n".join(lines), name)
                if not written:
                    self.fault(entry, f"its call of {name} has no line")
                    continue
                arguments = written[0][1]
                expected[name][place.written(arguments)] += 1
                # (a call with several targets needs all that any of them does: each takes its own)
                own = Space.describe(self.needs.targets_need((self.before_resolving(statement, target),),
                                                             self.after[id(statement)] & needs.SHARED, self.needs.need))
                for value, mask in own.items() if reached else ():
                    self.counts["values the calls need"] += 1
                    self.given(entry, statement, target, value, mask, arguments, writer)
        for name, kinds in expected.items():
            got = Counter(place.text_calls(name, kinds))
            if not got:
                self.counts["calls with no text"] += sum(kinds.values())
                continue
            same = kinds == got
            if not same and sum(kinds.values()) != sum(got.values()):
                same = set(kinds) == set(got)
                self.counts["by kinds alone"] += same
            self.counts["calls of the text"] += sum(got.values())
            if not same:
                more = [one for one in got if got[one] > kinds[one]]
                less = [one for one in kinds if kinds[one] > got[one]]
                self.fault(entry, f"{name} is called with", "; ".join(map(shown, more)) or "(fewer)",
                           "where it has to be", "; ".join(map(shown, less)) or "(fewer)")

    def before_resolving(self, statement, target):
        way = statement.entry if isinstance(statement, ir.TailCall) else None
        for one in self.needs.targets_of(statement):
            if self.emitter.resolve(self.needs.real.get(one, one), way)[0] == target:
                return one
        raise RuntimeError("handed_in.py: a call's target")

    def global_there(self, entry, statement, value, writer, reader):
        register = value[1]
        if not self.is_global(entry, register):
            self.fault(entry, f"{self.emitter.context_name(register)}, which {reader} needs, is a local variable here")
            return
        found, _ = self.names_reaching(entry, statement, register, writer)
        if found - {self.emitter.context_name(register)}:
            self.fault(entry, f"{self.emitter.context_name(register)}, which {reader} needs, is in",
                       ", ".join(sorted(map(str, found))))

    def given(self, entry, statement, target, value, mask, arguments, writer):
        """Checks what one call gives for one value its callee needs."""
        callee = self.emitter.names[target]
        what = f"gives {callee} for {self.value_text(value, mask)}"
        if value[0] == "r" and self.is_global(target, value[1]):
            if value[1] in signatures.SCRATCH_CONTEXT:
                self.global_there(entry, statement, value, writer, callee)
            return
        by_value, by_pointer = self.emitter.by_value(target), self.emitter.by_pointer(target)
        if value in by_value:
            at = by_value.index(value) - len(by_value) - len(by_pointer)
        elif value in by_pointer:
            at = by_pointer.index(value) - len(by_pointer)
        else:
            self.fault(entry, what, "nothing: its C does not take it")
            return
        if len(arguments) < -at:
            self.fault(entry, what, "nothing: the call has too few arguments")
            return
        argument = arguments[at]
        if value[0] == "r" and self.reaching[entry][id(statement)].get(value[1], frozenset(["entry"])) == {"entry"}:
            # (what the function started with: what is settled for it is for its calls too)
            mask &= ~(self.needs.settled_bits.get(entry, 0) >> 32 * value[1])
            if not mask:
                self.counts["values of calls settled with their function's"] += 1
                return
        if value[0] == "f":
            name = value_variable(writer, value)
            if variables_in(argument, name) != [name]:
                self.fault(entry, what, f"{argument}, not {name}")
            return
        found, from_entry = self.names_reaching(entry, statement, value[1], writer)
        if value[1] in signatures.CONTEXT and value[1] not in signatures.SCRATCH_CONTEXT:
            found = {self.emitter.context_name(value[1])}
        if len(found) != 1 or None in found:
            self.fault(entry, what, f"{argument}: its value is in", ", ".join(sorted(map(str, found))) or "no variable")
            return
        name = next(iter(found))
        if variables_in(argument, name) != [name]:
            self.fault(entry, what, f"{argument}, not {name}")
            return
        if from_entry and not mask & (self.entry_needs[entry] >> 32 * value[1] & FULL) \
                and value not in self.globals_of(entry):
            self.fault(entry, what, f"{argument}, which nothing sets on some way there")
            return
        widths = [writer.widths.get(name, 32)] + [bits_of(cast) for cast in re.findall(r"\((u?int\d+_t)\)", argument)]
        if value in by_value:
            widths.append(bits_of(dict(self.prototype(target)).get(self.emitter.param_name(target, value), "uint32_t")))
        if mask >> min(widths):
            self.fault(entry, what, f"{min(widths)} bits ({argument})")

    def outside(self, entries, registers, what):
        """Checks the functions something else runs (what: its name), which it gives only 'registers' (keys). Before
        run(), which takes them as called."""
        for entry in entries:
            if entry not in self.entry_needs:
                continue
            self.from_outside.add(entry)
            self.counts["functions called from outside"] += 1
            for value, mask in Space.describe(self.entry_needs[entry]).items():
                if value not in registers:
                    self.fault(entry, f"needs {self.value_text(value, mask)}, which {what} does not give it")

    def report(self, most=60):
        def listed(counts):
            return ", ".join(f"{count} {kind}" for kind, count in counts.items())
        lines = [f"handed in (tried on many values, not proved), {len(self.needs.settled)} needs settled by hand: "
                 + listed(self.counts),
                 "  before and after the cleaning: " + listed(self.compare.counts)]
        if self.left_out:
            lines.append("  not all taken, in functions nothing gets to: "
                         + ", ".join(sorted(self.emitter.names.get(entry, f"{entry:X}") for entry in self.left_out)))
        return lines + [f"  fault: {self.emitter.names.get(entry, f'{entry:X}')}: {what}"
                        for entry, what in self.faults[:most]]


class Definition:
    """What a statement puts in a register: compared by the statement itself, not by what it says."""

    def __init__(self, statement):
        self.statement = statement

    def __eq__(self, other):
        return isinstance(other, Definition) and self.statement is other.statement

    def __hash__(self):
        return id(self.statement)


def prototype_of(text):
    """[(a parameter's name, "*p_x" for a pointer; its type)] of a function's C."""
    head = text[:text.index("\n{")].split("\n")[-1]
    inside = head[head.index("(") + 1:head.rindex(")")]
    found = []
    for one in inside.split(","):
        match = re.fullmatch(r"\s*(.*?)\s*(\*?)(\w+)\s*", one)
        if match and match.group(1):
            kind, pointer, name = match.groups()
            found.append((f"*{name}" if pointer and name.startswith("p_") else name, kind + pointer))
    return found


def value_variable(writer, value):
    """The variable that holds a value where the function starts."""
    from .emit import value_name
    return writer.vars.entry_name(value[1]) if value[0] == "r" else value_name(value)


def variables_in(argument, name=None):
    """The variables an argument's text names. A word with a capital letter first is a macro or a global (RAM8,
    PlayerFlags), but for the variable looked for: the types name variables after their type or field (Object, SprKey).
    A field (->SprKey, .SprKey) is kept as it is written, so it is never the variable and an argument with one is not
    the variable alone."""
    return [word for word in re.findall(r"(?:->|\.)\s*[A-Za-z_]\w*|[A-Za-z_]\w*", argument)
            if word == name or word[0] in "-." or not NO_VARIABLE.fullmatch(word) and not re.match(r"u\b", word)]


def used(writer, name, text):
    """Whether a function's final text has a variable of its writer's."""
    if name is None or name in getattr(writer, "renumbered", {}).values():
        return False    # (another one has its name: renumbered() only gives a name that nothing has any more)
    return re.search(rf"(?<![\w.>]){final_name(writer, name)}\b", text[text.index("\n{"):]) is not None


def final_name(writer, name):
    """The name a variable of the writer has in the final text."""
    return getattr(writer, "renumbered", {}).get(name, name)


def shown(arguments):
    return "(" + ", ".join(arguments) + ")"


class Places:
    """A call's arguments, the same way in the writer's lines and in the final text: each variable by its name in the
    text, and the ones that are a pointer's (forward_results) as that pointer. '&x', 'x', '*p_x' and 'p_x' are not told
    apart: the compiler does."""

    def __init__(self, check, entry, writer, text):
        self.text = text
        self.pointers, self.forwarded = {}, {}
        for value in check.emitter.by_pointer(entry):
            name = check.emitter.param_name(entry, value)
            self.pointers[f"p_{name}"] = f"<{name}>"
            if value[0] != "r":
                continue
            for key, variable in writer.vars.names.items():
                if (key[1] if key[0] == "entry" else key[2]) == value[1] and variable in writer.forwarded:
                    self.forwarded[variable] = f"<{name}>"
        self.renumbered = getattr(writer, "renumbered", {})

    def written(self, arguments):
        """The arguments of a writer's line, with the names that write() gives its variables."""
        return tuple(self.argument(one, lambda word: self.forwarded.get(word, self.renumbered.get(word, word)))
                     for one in arguments)

    def final(self, arguments, variables=None):
        """The arguments of the final text; with 'variables', {a pointer: the variable whose value it was given}."""
        variables = variables or {}
        return tuple(self.argument(one, lambda word: variables.get(word, self.pointers.get(word, word)))
                     for one in arguments)

    @staticmethod
    def argument(text, change):
        text = re.sub(r"\(\*(p_\w+)\)", r"\1", text)    # ((*p_x) where the C needs the brackets)
        return re.sub(r"[&*]?(?<![\w.>])([A-Za-z_]\w*)", lambda match: change(match.group(1)), text)

    def text_calls(self, name, expected):
        """The arguments of each call in the text. Where the value is written through a result pointer right before the
        call that takes the pointer (handed_on: "*p_x = x; callee(p_x);"), they are the writer's with that variable
        if they are not with the pointer."""
        lines = self.text[self.text.index("\n{"):].split("\n")
        found = []
        for at, line in enumerate(lines):
            for _, arguments in calls_in("\n{\n" + line, name):
                as_they_are = self.final(arguments)
                variables = {}
                for before in reversed(lines[:at]):
                    match = re.fullmatch(r"\t+\*(p_\w+) = ([A-Za-z_]\w*);", before)
                    if match is None:
                        break
                    pointer, variable = match.groups()
                    if pointer in arguments and pointer not in variables:
                        variables[pointer] = variable
                changed = self.final(arguments, variables) if variables else as_they_are
                found.append(changed if as_they_are not in expected and changed in expected else as_they_are)
        return found
