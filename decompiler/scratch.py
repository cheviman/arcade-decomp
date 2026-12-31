# license:BSD-3-Clause
# copyright-holders:Sebastian Toyos
"""
Name:        scratch.py
Description: the places of the memory each function uses for its own, as variables of its own
Version:     0.1.0
Created:     31-12-2026
Modified:    31-12-2026
Author:      Sebastian Toyos

An assembly program with few registers has some bytes of the memory that any routine takes for what it is doing, and symbols.txt
has a name for what each family of them keeps there. A name in which nothing goes from one function to another is a variable of
each function that uses it, and this makes it one, before declared.py, which then declares it where it is first set, as any other.
Over C that declared.py has been over already it does that itself, to the functions it changes.

Which ones are so is told by the program itself (Passing): every way through it is followed, calls and all, byte by byte, and a name
stays in the memory if some reading of it may find what another function wrote, or what was there before. So does every other
name whose writing such a reading may find; and one whose place is taken with a "&".

tools/plain_rules/scratch.py says, of the game:

    PLACES = (the first place, the last)
    CLEARS = the names of the stretches of the work RAM that hold those places and are cleared whole
    REACH  = {a name whose place is taken with a "&": how many bytes are read from there on}
    SET    = {(function, name): why what the function reads there it has always written, which only the data can tell}
    TEXTS  = {function: [(what its C says, what to write for it)]}: a value's two bytes under a name each, and the like, before the rest;
             what it says may be several ways to say it, by the passes before, one of which is there (None: or none)
    LOOPS, DECLARED = what loops.py and declared.py are told of the game
"""
import re
from collections import Counter, defaultdict

from . import copies, declared, loops
from .c_text import Expression, Statement
from .copies import bare
from .leftovers import Unit
from .loops import called

STEPS = ("++", "--")


WRITERS = re.compile(r"\b(?:CLEAR|COPY)_FIELDS(?=\()")
WRITERS_SAID = re.compile(r"\b(?:clear|copy)_fields(?=\()")


class ScratchError(Exception):
    pass


def field(node):
    """The name of the work RAM's variable an expression is, or None"""
    return node.value[1:] if node.kind == "member" and node.value[0] == "." and node.parts[0].kind == "name" \
        and node.parts[0].value == "ram" else None


def expressions(statement):
    return [value for _, _, value in statement.names if value is not None] if statement.kind == "declare" else statement.expressions


class Passing:
    """Who wrote what each reading of a name finds, byte by byte, over every way through the program

    Of each function: what its bytes may have when it ends (a set of names, HERE and what the bytes had when it started), and the
    names that it, or what it calls, may read before anything of its own writes them. A call reads what the function called reads
    so, and leaves what that one leaves. The sets are numbers, a bit each: a name written by the function itself, and the same one
    written by what it calls."""

    START = 1

    def __init__(self, units, places, first, last, clears, sure=(), reach=None):
        self.units, self.places, self.first, self.size, self.clears, self.sure = units, places, first, last - first + 1, clears, sure
        self.asked = set()
        self.names = sorted(places) + sorted(clears)
        self.own = {name: 2 << 2 * at for at, name in enumerate(self.names)}
        self.byte = {name: tuple(sorted(one - first for one in found)) for name, found in {**places, **clears}.items()}
        for name, size in (reach or {}).items():
            at = min(self.byte[name])
            self.byte["&" + name] = tuple(range(at, at + size))
        self.used, self.through, self.calls, self.steps = {}, {}, {}, {}
        for name, unit in units.items():
            self.read(name, unit)
        self.touching()
        nothing = (self.START,) * self.size
        self.leaves, self.needs, self.found = dict.fromkeys(self.steps, nothing), dict.fromkeys(self.steps, {}), {}
        callers = defaultdict(set)
        for name in self.steps:
            for one in self.calls[name] & set(self.steps):
                callers[one].add(name)
        pending, waits = self.in_order(), set(self.steps)
        while pending:
            again = set()
            for name in pending:
                waits.discard(name)
                if self.follow(name):
                    again |= callers[name]
            pending = [name for name in self.in_order() if name in again]

    def in_order(self):
        """The functions, each after those it calls"""
        if not hasattr(self, "order"):
            self.order, seen = [], set()
            for name in self.steps:
                stack = [(name, iter(sorted(self.calls[name] & set(self.steps))))]
                if name in seen:
                    continue
                seen.add(name)
                while stack:
                    top, rest = stack[-1]
                    one = next((one for one in rest if one not in seen), None)
                    if one is None:
                        self.order.append(top)
                        stack.pop()
                    else:
                        seen.add(one)
                        stack.append((one, iter(sorted(self.calls[one] & set(self.steps)))))
        return self.order

    def read(self, name, unit):
        """What each step of a function reads, calls and writes, in order"""
        used, through, calls, steps = set(), set(), set(), {}
        way = copies.Way(unit.function, {})
        for atom in way.atoms:
            reads, called_, writes, places = [], [], [], {}

            def visit(node, over, target=False):
                of = field(node)
                if of in self.byte:
                    used.add(of)
                    if of in self.clears:
                        writes.append((of, True))
                    elif over and over[-1].kind == "unary" and over[-1].value == "&":
                        through.add(of)
                        if "&" + of not in self.byte:
                            raise ScratchError(f"scratch: {name} takes the place of {of}, and REACH does not say how far it goes")
                        reads.append(("&" + of, over))
                    elif not target:
                        reads.append((of, over))
                    return
                if node.kind == "call":
                    function = called(node)
                    calls.add(function)
                    if function in self.places or function and function.startswith("set_") and function[4:] in self.places:
                        link = function if function in self.places else function[4:]
                        used.add(link)
                        if function == link:
                            reads.append((link, over))
                        else:
                            writes.append((link, True))
                        through.add(link)
                written = loops.Effects.target(node)
                for part in node.parts:
                    inner = bare(part) if part is written else None
                    visit(part, over + (node,), inner is not None and node.kind == "assign" and node.value == "=" and part is inner)
                if written is not None and field(bare(written)) in self.byte:
                    writes.append((field(bare(written)), True))
                if node.kind == "call" and called(node) in self.units:
                    called_.append(node)
            for whole in nodes_of(way, atom):
                visit(whole, ())
            steps[atom.index] = (reads, called_, writes, [one.index for one in atom.after])
        self.used[name], self.through[name], self.calls[name] = used, through, calls
        self.steps[name] = steps, [one.index for one in way.ends]

    def touching(self):
        """Leaves only the functions that have to do with the bytes, themselves or by what they call"""
        some = {name for name in self.steps if self.used[name]}
        while True:
            more = {name for name in self.steps if name not in some and self.calls[name] & some}
            if not more:
                break
            some |= more
        self.steps = {name: self.steps[name] for name in self.steps if name in some}

    def follow(self, name):
        """Follows a function's ways once more; True if what it leaves or needs is another"""
        steps, ends = self.steps[name]
        nothing = (0,) * self.size
        states, needs, left = {0: (self.START,) * self.size}, {}, [0] * self.size
        pending = [0]
        ends = set(ends)

        def reading(of, state, by):
            if (name, of) in self.sure:
                if any(state[at] & ~self.own[of] for at in self.byte[of]):
                    self.asked.add((name, of))
                return
            for at in self.byte[of]:
                if state[at] & self.START:
                    needs.setdefault(of, set()).add(at)
                rest = state[at] & ~self.START & ~self.own.get(of, 0)
                if rest:
                    self.found.setdefault((name, of, by), {})[at] = self.found.get((name, of, by), {}).get(at, 0) | rest

        while pending:
            index = pending.pop()
            state = before = states[index]
            reads, called_, writes, after = steps[index]
            for node in called_:
                function = called(node)
                if function not in self.steps:
                    continue
                for of, bytes_ in self.needs[function].items():
                    for at in bytes_:
                        if state[at] & self.START:
                            needs.setdefault(of, set()).add(at)
                        # (here whoever wrote it, it goes from one function to another)
                        if state[at] & ~self.START:
                            one = self.found.setdefault((name, of, function), {})
                            one[at] = one.get(at, 0) | state[at] & ~self.START
                leaves = self.leaves[function]
                state = tuple(self.theirs(leaves[at]) | (state[at] if leaves[at] & self.START else 0) for at in range(self.size))
            for of, over in reads:
                inside = {id(one) for one in over}
                others = [node for node in called_ if id(node) not in inside]
                reading(of, before, None)
                if others and state is not before:
                    reading(of, state, None)
            for of, all_ in writes:
                state = list(state)
                for at in self.byte[of]:
                    state[at] = self.own[of] | (0 if all_ else state[at])
                state = tuple(state)
            if index in ends:
                left = [one | other for one, other in zip(left, state)]
            for one in after:
                had = states.get(one, nothing)
                new = tuple(a | b for a, b in zip(had, state))
                if new != had:
                    states[one] = new
                    pending.append(one)
        left = tuple(left)
        if left == self.leaves[name] and needs == self.needs[name]:
            return False
        self.leaves[name], self.needs[name] = left, needs
        return True

    def theirs(self, mask):
        """The names a function called wrote, as written by another"""
        ours = mask & self.ours
        return mask & ~ours & ~self.START | ours << 1

    @property
    def ours(self):
        if not hasattr(self, "_ours"):
            self._ours = sum(self.own.values())
        return self._ours

    def told(self, mask):
        return {name for name, bit in self.own.items() if mask & (bit | bit << 1)}

    def passed(self):
        """{name read: {(function, function called or None): {name written}}}: what a function finds that another one left"""
        said = defaultdict(lambda: defaultdict(set))
        for (name, of, by), bytes_ in self.found.items():
            for mask in bytes_.values():
                said[of][name, by] |= self.told(mask)
        return said


class Links:
    """ram.h's functions of a name that holds an address: "x()" and "set_x(...)", and what they give"""

    def __init__(self, facts, places):
        self.kinds = {name: facts.gives[name] for name in places if name in facts.links}

    def of(self, node):
        """(the name, True where it is set) of a call of one of them, or (None, False)"""
        name = called(node) if node.kind == "call" else None
        if name in self.kinds:
            return name, False
        if name and name.startswith("set_") and name[4:] in self.kinds:
            return name[4:], True
        return None, False


def variables_in(function):
    """The names of a function's own: what it takes and what it declares"""
    found = {param[2] for param in function.params}
    for statement in (inner for outer in function.body for inner in outer.walk()):
        for one in (statement, *(statement.other if statement.kind == "for" else ())):
            if one.kind == "declare":
                found |= {name for name, *_ in one.names}
    return found


def localised(unit, names, kinds, links):
    """Those names of the work RAM as variables of the function, set to nothing at its top"""
    def visit(node):
        for part in node.parts:
            visit(part)
        link, sets = links.of(node)
        if field(node) in names:
            if kinds[field(node)][1]:
                raise ScratchError(f"{unit.name}: {field(node)}, an address, as a number")
            node.kind, node.value, node.parts = "name", node.value[1:], []
        elif link in names and sets:
            node.kind, node.value, node.parts = "assign", "=", [Expression("name", link, [], 0, 0), node.parts[1]]
        elif link in names:
            node.kind, node.value, node.parts = "name", link, []
    for statement in list(unit.statements()):
        for one in (statement, *(statement.other if statement.kind == "for" else ())):
            for node in expressions(one):
                visit(node)
    unit.function.body = [declared.declaration(kinds[name][0], [(name, kinds[name][1], declared.nothing(kinds[name][1]))])
                          for name in sorted(names)] + unit.function.body
    unread(unit, names)
    stepped(unit.function.body, names)


def unread(unit, names):
    """Without what is written in a variable that nothing reads; what a function called there does is done all the same"""
    read = Counter()

    def visit(node, top):
        written = loops.Effects.target(node) if top else None
        if written is not None and written.kind == "name" and written.value in names:
            for part in node.parts[1:]:
                visit(part, False)
            return
        read[node.value] += node.kind == "name"
        for part in node.parts:
            visit(part, False)
    for statement in unit.statements():
        for one in (statement, *(statement.other if statement.kind == "for" else ())):
            for node in expressions(one):
                visit(node, one.kind == "expression")
    gone = {name for name in names if not read[name]}
    if not gone:
        return gone

    def swept(statements):
        found = []
        for statement in statements:
            statement.body = swept(statement.body)
            if statement.kind != "for":
                statement.other = swept(statement.other)
            written = loops.Effects.target(statement.expressions[0]) if statement.kind == "expression" else None
            if written is not None and written.kind == "name" and written.value in gone:
                value = bare(statement.expressions[0].parts[1]) if len(statement.expressions[0].parts) > 1 else None
                if value is None or not any(one.kind == "call" and not loops.macro(called(one) or "x") for one in value.walk()):
                    continue
                if value.kind != "call":
                    raise ScratchError(f"{unit.name}: what is called for {written.value}, which nothing reads")
                statement.expressions[0] = value
            found.append(statement)
        return found
    body = unit.function.body
    for name in gone:
        body = declared.without(body, name)
    unit.function.body = swept(body)
    return gone


def stepped(statements, names):
    """A test that steps one of the variables, "while (--left != 0)", as the step and the test"""
    at = 0
    while at < len(statements):
        statement = statements[at]
        for part in (statement.body, statement.other):
            stepped(part, names)
        if statement.kind in ("if", "do", "switch", "return", "expression") and statement.expressions:
            steps = [node for node in statement.expressions[0].walk() if node.kind == "unary" and node.value in STEPS
                     and node.parts[0].kind == "name" and node.parts[0].value in names]
            if len(steps) == 1 and steps[0] is not statement.expressions[0]:
                node, = steps
                step = Statement("expression", 0)
                step.expressions = [Expression("postfix", node.value, [node.parts[0]], 0, 0)]
                node.kind, node.value, node.parts = "name", node.parts[0].value, []
                if statement.kind == "do":
                    if loops.leaves(statement.body, ("continue",)):
                        raise ScratchError("a loop gone on with, whose test steps a variable")
                    if statement.body[0].kind != "block":
                        raise ScratchError("a do with no block")
                    statement.body[0].body.append(step)
                else:
                    statements.insert(at, step)
                    at += 1
        at += 1


def nodes_of(way, atom):
    """The expressions a step of a function works out"""
    statement = atom.statement
    if statement is None:
        # (the start of a for, before its test)
        after = way.atoms[atom.index + 1] if atom.index and atom.index + 1 < len(way.atoms) else None
        if after is None or after.statement is None or after.statement.kind != "for" or after.number or after not in atom.after:
            return []
        return [value for first in after.statement.other for value in expressions(first)]
    if statement.kind == "for":
        return statement.expressions[atom.number:atom.number + 1]
    return expressions(statement)


def way(rules, text):
    """The rules of a function whose C the passes that go before may say in two ways, by a stretch only one has ({the stretch: its
    rules, None: those of any other})"""
    return next(some for one, some in rules.items() if one is None or one in text) if isinstance(rules, dict) else rules


def rewritten(texts, rules):
    """The texts with what the game's rules say changed in some of them. A stretch may be said in several ways, one of which is there
    (None: or none), by the passes that go before"""
    done, rules, wrong = dict(texts), dict(rules), []
    for key, text in texts.items():
        title = re.search(r"^(?:static )?\w[^\n;]*?(\w+)\([^\n;]*\)$", text, re.M)
        for old, new, *many in way(rules.pop(title[1], ()), text) if title else ():
            ways = [old] if isinstance(old, str) else old
            there = next((one for one in ways if one and done[key].count(one) == (many[0] if many else 1)), None)
            if there:
                done[key] = done[key].replace(there, new)
            elif None not in ways:
                wrong.append(f"{title[1]}: {done[key].count(ways[0])} times in it: {ways[0]}\n{done[key]}")
    wrong += [f"no function {title}" for title in rules]
    if wrong:
        raise ScratchError("scratch: TEXTS: " + "\n".join(wrong))
    return done


def at_the_top(text):
    """The text with its variables declared at its top, as loops.py wants them, where declared.py has been over it before"""
    unit = declared.Function(text)
    body = unit.function.body or []
    first = next((number for number, one in enumerate(body) if one.kind != "declare"), len(body))
    if not any(inner.kind == "declare" for one in body[first:] for inner in (*one.walk(), *one.other)):
        return text
    declared.raised(unit)
    return unit.text()


def declared_again(texts, plain, own, facts, said):
    """The functions of 'own' with each variable declared where it is first set, where declared.py had been over the C before; one
    that cannot be read so, as 'plain' has it"""
    units, keys = {}, {}
    for key, text in texts.items():
        unit = declared.Function(text)
        if unit.function.body:
            declared.raised(unit)
        units[unit.name], keys[unit.name] = unit, key
    declared.Function.outs = declared.Outs({name: unit.function for name, unit in units.items()})
    there = "\n".join(texts.values())
    said = {**said, "CALM": [name for name in said.get("CALM", ()) if f"{name}(" in there]}
    # (a name given the first time is there already, or its variable went with what a pass after that took out: by_name.py)
    said["NAMES"] = {(name, old): new for (name, old), new in said.get("NAMES", {}).items()
                     if name in units and re.search(rf"(?<![>.])\b{old}\b", texts[keys[name]]) and not re.search(rf"\b{new}\b", texts[keys[name]])}
    said["PARTS"] = {}
    effects, done = loops.Effects(units, facts, said), dict(texts)
    for name in own:
        try:
            declared.Declarer(units[name], facts, effects, said).run()
        except copies.Unreadable:
            done[keys[name]] = plain[keys[name]]
            continue
        done[keys[name]] = units[name].text()
    return done


class Notes:
    """The comments inside the functions' bodies: a call each while the C is read and written back, which drops comments"""

    LINE = re.compile(r"(?m)^(\t+)(/\*.*?\*/)$", re.S)
    AFTER = re.compile(r"(?m)^(\t+)(\S.*?;)( +/\*[^\n]*\*/)$")

    def __init__(self):
        self.kept = []

    def keep(self, comment):
        self.kept.append(comment)
        return f"NOTE_{len(self.kept) - 1}();"

    def aside(self, text):
        text = self.LINE.sub(lambda found: found[1] + self.keep(found[2]), text)
        return self.AFTER.sub(lambda found: f"{found[1]}{found[2]}\n{found[1]}{self.keep(found[3])}", text)

    def back(self, text):
        text = re.sub(r"\n+\t+NOTE_(\d+)\(\);", lambda found: self.kept[int(found[1])] if self.kept[int(found[1])][0] == " "
                      else found[0], text)
        return re.sub(r"NOTE_(\d+)\(\);", lambda found: self.kept[int(found[1])], text)


def written_back(unit, text):
    """Whether a function is written back as its text has it, but for the blank line after a body's first declarations"""
    return unit.same or not unit.function.body or re.sub(r"\n+", "\n", unit.text()) == re.sub(r"\n+", "\n", text)


class Without:
    """The work RAM's declarations and what goes after them, without the functions (links.py) of some names"""

    def __init__(self, declarations, names):
        self.declarations, self.names = declarations, names

    def __call__(self):
        return without_links(self.declarations(), self.names)


def without_links(lines, names):
    found, at = [], 0
    while at < len(lines):
        title = re.match(r"static inline .*?(\w+)\(", lines[at])
        if title and re.sub(r"^set_", "", title[1]) in names and lines[at + 1] == "{":
            at = lines.index("}", at) + 1
            if found and not found[-1]:
                found.pop()
            continue
        found.append(lines[at])
        at += 1
    return found


def tidy(texts, prototypes, parts, opened, said, report=print):
    """The program's C and prototypes ({entry: text}), changed; see plainer.py"""
    first, last = said["PLACES"]
    fields = opened.structure.fields
    facts = loops.Facts(prototypes, parts, opened)
    places = {name: set(range(one.address, one.address + one.size)) for name, one in fields.items() if first <= one.address <= last}
    links = Links(facts, places)
    kinds = {name: links.kinds.get(name) or (f"{'' if fields[name].signed else 'u'}int{fields[name].bits}_t", 0) for name in places}
    notes = Notes()
    done = {key: notes.aside(text) for key, text in rewritten(texts, said.get("TEXTS", {})).items()}
    units, keys = {}, {}
    for key, text in done.items():
        unit = Unit(text)
        units[unit.name], keys[key] = unit, unit.name
        if not written_back(unit, text):
            raise ScratchError(f"scratch: {unit.name} is not written back as it was:\n{text}\n{unit.text()}")
    whole = {name: set(range(first, last + 1)) for name in said.get("CLEARS", ())}
    passing = Passing(units, places, first, last, whole, said.get("SET", {}), said.get("REACH", {}))
    unasked = set(said.get("SET", {})) - passing.asked
    if unasked:
        raise ScratchError("scratch: SET, and it is told without it: " + ", ".join(f"{name}'s {of}" for name, of in sorted(unasked)))
    if any(None in passing.calls[name] for name in passing.steps):
        raise ScratchError("scratch: a function called by its address")
    kept = {name for name in places if fields[name].count or fields[name].record}
    for name, taken in passing.through.items():
        kept |= {one for one in taken if one not in links.kinds and one in places}
    for name, found in passing.passed().items():
        kept |= {name, *(one for ones in found.values() for one in ones)}
    for needed in passing.needs.values():
        kept |= set(needed)
    kept &= set(places)
    count, own = Counter(), {}
    for name, unit in units.items():
        names = passing.used[name] - kept - set(whole)
        if not names:
            continue
        if names & variables_in(unit.function):
            raise ScratchError(f"scratch: {name} has a {', '.join(sorted(names & variables_in(unit.function)))} of its own")
        for one in names:
            for other in names:
                if one < other and places[one] & places[other]:
                    count["shared"] += 1       # (told: nothing written by one name is read by the other)
        localised(unit, names, kinds, links)
        unit.changed = True
        own[name] = names
        count["variables"] += len(names)
    for key, name in keys.items():
        if name in own:
            done[key] = units[name].text()
    links_too = "|".join(sorted(links.kinds)) or "$."
    used = {found[1] or found[2] for text in texts.values()
            for found in re.finditer(rf"\bram\.(\w+)|\b(?:set_)?({links_too})\(", text)} & set(places)
    # (one that no function here uses is the board's)
    for name in used - kept:
        del fields[name]
    gone = (used - kept) & set(links.kinds)
    opened.structure.declarations = Without(opened.structure.declarations, gone)
    parts.links = [line for line in parts.links if re.sub(r"^set_", "", re.search(r"(\w+)\(", line)[1]) not in gone]
    report(f"scratch:    {len(used)} names of {first:04X}-{last:04X} the game uses, {len(used - kept)} "
           f"of them variables of each function that uses them ({count['variables']} in {len(own)} functions), "
           f"{len(kept & used)} that pass from one function to another; {len(passing.steps)} functions followed")
    # (loops.py takes a name in capitals for one that writes nothing: these two do write, as any other function)
    whole_c = "\n".join(done.values())
    of_loops = said.get("LOOPS", {})
    of_loops = {**of_loops, "CALM": [name for name in of_loops.get("CALM", ()) if f"{name}(" in whole_c]}
    plain = {key: WRITERS.sub(lambda found: found[0].lower(), text) for key, text in done.items()}
    raised = {key: at_the_top(text) for key, text in plain.items()}
    again = loops.tidied(raised, facts, of_loops, report)
    if raised != plain:
        again = declared_again({key: again[key] if keys[key] in own else text for key, text in plain.items()}, plain, own, facts,
                               said.get("DECLARED", {}))
    return {key: notes.back(WRITERS_SAID.sub(lambda found: found[0].upper(), again[key]) if keys[key] in own else done[key])
            for key in done}, prototypes
