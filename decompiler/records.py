# license:BSD-3-Clause
# copyright-holders:Sebastian Toyos
"""
Name:        records.py
Description: the variables that hold the address of a record of the program's data as pointers to it, and the data a
             function names by its address as what it is
Version:     0.1.0
Created:     30-12-2026
Modified:    30-12-2026
Author:      Sebastian Toyos

A game's profile turns it on (RECORDS = True). It is the last step over the C the decompiler has written, after demand.py's.
The program goes through its data by addresses, and the C with it: "vector_set_hit_box(object, ninja_body_box_ADDRESS);",
and there HIT_BOX(box)->width_depth, the record at the number 'box' holds. Two parts:

  Cursors: an address a step into a record is the record's: "y_at = record + 2u; ... PLACEMENT(y_at - 0x2u)->y" is
  "PLACEMENT(record)->y";

  Records: a variable or a parameter that is only that, the address of records of one structure, is a pointer to it:
  "const struct hit_box *box", "box->width_depth", and what is given to it a record: ninja_body_box, a table the game loads
  by name (its type is what this step finds out: Records.typed), &wrestler_hit_boxes[n], or, where the address comes from a
  table or the game's variables, HIT_BOX(object->hit_box), whose pointer lasts, and DATA_LIST(struct hit_box, address) where the
  function goes on from it to the ones that follow.

The same goes for the address of plain values, a text or a list of speeds: "const uint8_t *text", "*text", "speeds[n]". What
is added to an address goes round at 16 bits and to a pointer does not: it is a pointer where that cannot be told apart.

A variable of the caller's that a routine moves on goes the same way: "const uint8_t **p_text", given "&text".

A pointer that goes through a list of bytes and is put in the game's state (a field of its memory) is put there as the
place the program holds for that byte, data_place(pointer), and read back with DATA_LIST; a rule asks for that place by
writing data_place(address). A record at such a place is DATA_AT(struct child_object, pointer).

The data is read through a bank the program chose. A function of the window has its own bank there whenever it runs, whatever
the ones it calls choose. One of the program that is always there and that chooses a bank, or calls what does, keeps its
addresses, but for those that can only be of data that is always there too, and those only read while the bank is the one
their value was taken in (Banks): the pointer is made there, and lasts whatever is chosen after.

A record whose fields the program also goes through a byte at a time (a picture's size and colour, then its tiles) is a list of
bytes, if the profile says so (RECORDS = {"bytes": (structures)}): "cells[4]", "data_word(picture)"; and one it goes through a
word at a time a list of words ("words").
"""
import copy
import re

from . import copies
from .board_calls import Locals, Rewriting, Rule
from .c_text import Expression, Statement
from .copies import bare, said
from .leftovers import Unit

WORD = "uint16_t"
BYTE, SIGNED_BYTE = (0, 0xFF), (-0x80, 0x7F)
WIDTHS = {"uint8_t": BYTE, "int8_t": SIGNED_BYTE, "uint16_t": (0, 0xFFFF), "int16_t": (-0x8000, 0x7FFF)}
LIST_OF = "DATA_LIST"                          # the runtime's: what is at an address, with what follows it
WORD_OF = "data_word"                          # the runtime's: the two bytes at a pointer, the first the high one
PLACE_OF = "data_place"                        # the runtime's: the place of the byte a list's pointer is at
RECORD_AT = "DATA_AT"                          # the runtime's: the record at a list's pointer
BYTES = "uint8_t"
NAMED = re.compile(r"^(\w+)_ADDRESS$")
STEPS = ("+", "-")


def name_of(name):
    return Expression("name", name, [], 0, 0)


def number_at(value):
    return Expression("number", f"{value}u" if value < 10 else f"0x{value:X}u", [], 0, 0)


def called(node):
    return node.parts[0].value if node.kind == "call" and node.parts[0].kind == "name" else None


# ---- the addresses a step into a record ----

def stepped(node):
    """(the variable, the number added to it) of "x + 2u", "x - 2u", "x"; None of anything else"""
    node = bare(node)
    if node.kind == "name":
        return node.value, 0
    if node.kind == "binary" and node.value in STEPS and copies.number_of(bare(node.parts[1])) is not None:
        inner = stepped(node.parts[0])
        if inner is not None:
            count = copies.number_of(bare(node.parts[1]))
            return inner[0], inner[1] + (count if node.value == "+" else -count)
    return None


def pointed(node):
    """"*p_text" of the expression "*p_text"; None of anything else"""
    node = bare(node)
    return "*" + bare(node.parts[0]).value if node.kind == "unary" and node.value == "*" \
        and bare(node.parts[0]).kind == "name" else None


def variable_of(name):
    """The expression of a variable, or of what a parameter points at"""
    return Expression("unary", "*", [name_of(name[1:])], 0, 0) if name.startswith("*") else name_of(name)


def one_term(node):
    """'node' as something an index or an arrow can follow"""
    return node if node.kind in ("name", "call", "index", "member", "paren") else Expression("paren", None, [node], 0, 0)


def step_from(name, count):
    if not count:
        return name_of(name)
    return Expression("binary", "+" if count > 0 else "-", [name_of(name), number_at(abs(count))], 0, 0)


class Cursors(Locals):
    """One function's"""
    macros = {}

    def outer(self, slot):
        """(what the whole of "x + 2u - 2u" is around a use of x: "record" for a record's address, "step" for the value a
        variable takes, its parent, the place in it), or None"""
        node, above = slot.node, list(slot.path)
        while above and isinstance(above[-1], Expression) and (above[-1].kind == "paren" or above[-1].kind == "binary"
                and above[-1].value in STEPS and above[-1].parts[0] is node
                and copies.number_of(bare(above[-1].parts[1])) is not None):
            node = above.pop()
        if not above or not isinstance(above[-1], Expression):
            return None
        parent = above[-1]
        place = next(place for place, part in enumerate(parent.parts) if part is node)
        if parent.kind == "call" and called(parent) in self.macros:
            return "record", parent, place
        if parent.kind == "assign" and parent.value == "=" and place == 1 and parent.parts[0].kind == "name" \
                and parent.parts[0].value in self.variables and self.variables[parent.parts[0].value].type == WORD:
            return "step", parent, place
        if parent.kind == "assign" and parent.value == "=" and place == 1 and pointed(parent.parts[0]) \
                and (WORD, 1) == next(((kind, stars) for kind, stars, one, *_ in self.function.params
                                       if "*" + one == pointed(parent.parts[0])), None):
            return "step", parent, place
        return None

    def run(self):
        count = 0
        while True:
            self.look()
            if not self.one():
                return count
            count += 1
            self.tidy()

    def one(self):
        pairs = [(number, atom, self.assignment(atom)) for number, (atom, _) in enumerate(self.reached.definitions)
                 if atom.index in self.reached.live]
        read = {stepped(node.parts[1])[0] for statement in self.function.body for inner in statement.walk()
                for expression in inner.expressions for node in expression.walk()
                if node.kind == "call" and called(node) in self.macros and stepped(node.parts[1]) is not None}
        for number, atom, pair in pairs:
            if pair is None:
                continue
            name, step = pair[0], stepped(pair[1])
            if step is None or not step[1] or step[0] == name or step[0] not in self.variables \
                    or self.variables[name].type != WORD or self.variables[step[0]].type != WORD:
                continue
            source, count = step
            uses = self.reached.uses.get(number, [])
            if not uses or any(self.reached.reaching[one.index, at] != 1 or one.events[at][0] != "use" for one, at in uses):
                continue
            slots = [one.events[at][2] for one, at in uses]
            outer = [self.outer(slot) for slot in slots]
            if None in outer or not any(kind == "record" or parent.parts[0].value in read for kind, parent, _ in outer):
                continue
            if not self.stands(atom, name, source) and not self.later(atom, name, source, slots):
                continue
            for _, parent, place in outer:
                left = stepped(parent.parts[place])
                parent.parts[place] = step_from(source, left[1] + count)
            self.gone.add(id(atom.statement))
            return True
        return False

    def later(self, atom, name, source, slots):
        """"at = place + 2u; place = at + 2u; ... X(at - 2u) ...": the step of 'place' after what reads the record it was
        at; False if it cannot go there"""
        around, at = self.lists()[id(atom.statement)]
        for place in range(at + 1, len(around)):
            statement = around[place]
            node = bare(statement.expressions[0]) if statement.kind == "expression" else None
            if node is not None and node.kind == "assign" and node.parts[0].kind == "name" and node.parts[0].value == source:
                step = stepped(node.parts[1]) if node.value == "=" else None
                if step is None or step[0] != name:
                    return False
                inside = {id(inner) for inner in statement.walk()}
                before = {id(inner) for one in around[at + 1:place] for inner in one.walk()}
                rest = [slot for slot in slots if id(slot.statement) not in inside | before]
                last = self.last_reader(around, place + 1, rest, source) if rest else None
                if last is None:
                    return False
                around.insert(last, around.pop(place))
                return True
            if statement.kind != "expression" or any(part.kind == "name" and part.value == source and part is not None
                                                     for part in statement.expressions[0].walk()
                                                     if node is not None and node.kind == "assign" and part is node.parts[0]):
                return False
        return False


# ---- the bank a variable is read in ----

class Banks:
    """Which variables of one function are only read with the bank chosen that was chosen when they were given their value
    (a parameter: when the function was called). 'bank' is the program's variable that holds the bank, 'calls' the functions
    that change it, 'leaving' {those of them that leave a bank that is known: it}. A bank is known by a mark: the one at the
    function's start, a number, or the step that chose it; one saved in a variable and put back is the one it was"""

    def __init__(self, function, bank, calls, leaving, units):
        self.bank, self.calls, self.leaving, self.units = bank, calls, leaving, units
        look = Locals(function)
        look.look()
        self.variables, self.way = look.variables, look.way

    def states(self):
        """{an atom's number: (the bank chosen, {variable: the bank its value is of}, {where a bank is saved: it})}
        at its start, for those the function can get to"""
        entry = ("entry", {name: "entry" for name in self.variables}, {})
        found, pending = {0: entry}, [self.way.entry]
        while pending:
            atom = pending.pop()
            state = self.step(atom, found[atom.index])[0]
            for after in atom.after:
                new = state if after.index not in found else self.meet(found[after.index], state, after.index)
                if found.get(after.index) != new:
                    found[after.index] = new
                    pending.append(after)
        return found

    def meet(self, one, other, at):
        """The state where two ways join: what is of the bank chosen on both is of the bank chosen"""
        bank = one[0] if one[0] == other[0] else ("meet", at)

        def joined(a, b, key):
            if a == one[0] and b == other[0]:
                return bank
            return a if a == b and a != bank else ("other", at, key)
        values = {name: joined(one[1][name], other[1][name], name) if name in one[1] and name in other[1]
                  else one[1].get(name, other[1].get(name)) for name in set(one[1]) | set(other[1])}
        return bank, values, {key: joined(mark, other[2][key], key) for key, mark in one[2].items() if key in other[2]}

    def step(self, atom, state):
        """(the state after an atom, the variables it reads in another bank than theirs)"""
        bank, values, saved = state[0], dict(state[1]), dict(state[2])
        wrong = {event[1] for event in atom.events if event[0] != "def" and values.get(event[1], bank) != bank}
        statement = atom.statement
        expressions = [] if statement is None else list(statement.expressions)
        if statement is not None and statement.kind == "for" and statement.other:
            expressions += statement.other[0].expressions
        nodes = [node for one in expressions for node in one.walk()]

        def chosen(mark):
            """The bank is another one now: what was of an earlier one chosen at this step is not of it"""
            for held in (values, saved):
                for key in [key for key, one in held.items() if one == mark]:
                    held[key] = ("old", atom.index, key)
            return mark

        for node in nodes:
            if node.kind == "call" and called(node) in self.units:
                # (what a routine that is called saves in the game's variables is not what was saved there)
                saved = {key: mark for key, mark in saved.items() if key in self.variables}
                if called(node) in self.calls:
                    mark = self.leaving.get(called(node))
                    if mark != "entry":
                        bank = mark or chosen(("call", atom.index))
        for node in nodes:
            if node.kind not in ("assign", "postfix", "unary") or node.kind != "assign" and node.value not in ("++", "--"):
                continue
            target = said(node.parts[0])
            plain = node.kind == "assign" and node.value == "="
            source = said(bare(node.parts[1])) if plain else None
            if target == self.bank:
                number = copies.number_of(bare(node.parts[1])) if plain else None
                if number is not None:
                    bank = ("number", number)
                else:
                    bank = saved[source] if source in saved else chosen(("chosen", atom.index))
            elif source == self.bank:
                saved[target] = bank
            else:
                saved.pop(target, None)
        if statement is not None and statement.kind == "declare":
            for name, _, value in statement.names:
                if value is not None and said(value) == self.bank:
                    saved[name] = bank
                else:
                    saved.pop(name, None)
        values.update({event[1]: bank for event in atom.events if event[0] == "def"})
        return (bank, values, saved), wrong

    def unmoved(self):
        """The variables read only in their own bank"""
        wrong = set()
        for atom, state in ((self.way.atoms[number], state) for number, state in self.states().items()):
            wrong |= self.step(atom, state)[1]
        return set(self.variables) - wrong

    def leaves(self):
        """The mark of the bank the function always leaves: the one it found, or a number; None where that is not known"""
        states = self.states()
        ends = {self.step(atom, states[atom.index])[0][0] for atom in self.way.ends if atom.index in states}
        mark = ends.pop() if len(ends) == 1 else None
        return mark if mark == "entry" or mark is not None and mark[0] == "number" else None


def banked(units, selecting, bank):
    """{(function, variable)} of the functions that change the bank whose variables are only read in their own bank"""
    calls = {name: {called(node) for statement in unit.statements() for one in statement.expressions
                    for node in one.walk() if node.kind == "call"} for name, unit in units.items()}
    changing = {name for name, unit in units.items() if name in selecting or any(
        node.kind == "assign" and said(node.parts[0]) == bank
        for statement in unit.statements() for one in statement.expressions for node in one.walk())}
    while True:
        more = changing | {name for name, some in calls.items() if some & changing}
        if more == changing:
            break
        changing = more
    ways = {}
    for name in changing:
        try:
            ways[name] = Banks(units[name].function, bank, changing, {}, units)
        except copies.Unreadable:
            pass
    leaving = {}                 # (found from those that call none: what is not proved is not known)
    while True:
        more = {}
        for name, way in ways.items():
            way.leaving = leaving
            mark = None if name in leaving else way.leaves()
            if mark:
                more[name] = mark
        if not more:
            break
        leaving.update(more)
    found = set()
    for name, way in ways.items():
        way.leaving = leaving
        found |= {(name, one) for one in way.unmoved()}
    return found


# ---- the variables that are a record's address ----

class Records:
    """'macros' {MACRO: the type at the address it is given ("struct hit_box", "uint8_t")}, 'words' the macros that read two
    bytes as a word, 'sizes' {type: its bytes}, 'places' {name of data: its type, None where it has none}, 'given': the
    functions the runtime calls, 'fields' {name of a record's field: its types}. After choose() and rewrite(): 'pointers'
    {(function, variable): type}, 'typed' {name of data: type}, 'whole_ones' the names of data read past their first one"""

    def __init__(self, units, macros, words, sizes, places, given, fields, select, windowed=(), fixed=(), layouts=None,
                 bank=None):
        """'windowed': the functions of the window; 'fixed': the names of the data that is always there; 'layouts': {structure
        that is a list of plain values: (their type, {field: (its offset, its type)})}"""
        self.windowed, self.fixed, self.layouts = set(windowed), set(fixed), layouts or {}
        self.units, self.macros, self.sizes, self.places, self.given = units, macros, sizes, places, given
        self.words, self.fields = words, fields
        self.macro_of = {}
        for macro, struct in macros.items():
            if macro not in words:
                self.macro_of.setdefault(struct, macro)
        self.types = {}
        for name, unit in units.items():
            types = {one: (kind, stars) for kind, stars, one, *_ in unit.function.params}
            for statement in unit.statements():
                if statement.kind == "declare":
                    types.update({one: (statement.type, stars) for one, stars, _ in statement.names})
            # (what a parameter points at is a variable as the others: "*p_text")
            types.update({"*" + one: (WORD, 0) for kind, stars, one, *_ in unit.function.params if (kind, stars) == (WORD, 1)})
            self.types[name] = types
        self.params = {name: [one[2] for one in unit.function.params] for name, unit in units.items()}
        self.selecting = self.selectors(select)
        self.banked = banked(units, self.selecting, bank) if bank else set()
        self.typed = {name: struct for name, struct in places.items() if struct}
        self.whole_ones = set()

    def selectors(self, select):
        """The functions that choose the bank the data is read through, by themselves or by what they call"""
        calls = {name: {called(node) for statement in unit.statements() for one in statement.expressions
                        for node in one.walk() if node.kind == "call"} for name, unit in self.units.items()}
        found = {select}
        while True:
            more = {name for name, some in calls.items() if some & found} | {select}
            if more == found:
                return found
            found = more

    def variable(self, name, node):
        node = bare(node)
        while node.kind == "cast" and node.value == WORD:
            node = bare(node.parts[0])
        one = pointed(node) or (node.value if node.kind == "name" else None)
        return one if self.types[name].get(one) == (WORD, 0) else None

    def link(self, one, other):
        """Two names of one variable: what a parameter points at, and the caller's"""
        self.shared |= {one, other}
        for a, b in ((one, other), (other, one)):
            self.uses[a].append(("to", b))
            self.sources.setdefault(b, []).append(("from", a))

    def read_as(self, struct):
        """The type of the pointer a structure is read through"""
        return self.layouts[struct][0] if struct in self.layouts else struct

    # ---- which ----

    def collect(self):
        """{(function, variable): [("record", struct) | ("to", another variable) | ("over", terms, function) | ("bad",)]}, and what each is given"""
        self.sources, self.shared = {}, set()
        self.uses = {(name, one): [] for name, types in self.types.items() for one, kind in types.items() if kind == (WORD, 0)}
        for name, unit in self.units.items():
            for statement in unit.statements():
                if statement.kind == "declare":
                    for one, stars, value in statement.names:
                        if value is not None:
                            self.value(name, (name, one) if self.types[name][one] == (WORD, 0) else None, value)
                    continue
                for node in statement.expressions:
                    self.visit(name, node)

    def value(self, name, target, node):
        """'node' is put in 'target', a variable (None: one that is no address)"""
        terms = self.terms(node)
        base = self.variable(name, terms[0][1]) if terms[0][0] > 0 else None
        if base is not None and target is not None:
            self.sources.setdefault(target, []).append(("from", (name, base)))
            if len(terms) > 1:
                self.uses[name, base].append(("over", terms[1:], name))
            self.uses[name, base].append(("to", target))
            terms = terms[1:]
            for _, term in terms:
                self.visit(name, term)
            return
        inner = bare(node)
        if inner.kind == "ternary" and target is not None:
            self.visit(name, inner.parts[0])
            for part in inner.parts[1:]:
                self.value(name, target, part)
            return
        if target is not None and copies.number_of(inner) != 0:
            named = terms[0][0] > 0 and terms[0][1].kind == "name" and NAMED.match(terms[0][1].value)
            self.sources.setdefault(target, []).append(("named", named[1], terms[1:], name) if named else ("other",))
        self.visit(name, node)

    def terms(self, node):
        """[(sign, term)] of a sum"""
        node = bare(node)
        while node.kind == "cast" and node.value == WORD:
            node = bare(node.parts[0])
        if node.kind == "binary" and node.value in STEPS:
            left, right = self.terms(node.parts[0]), self.terms(node.parts[1])
            if node.value == "-":
                right = [(-sign, term) for sign, term in right]
            return left + right
        return [(1, node)]

    def visit(self, name, node):
        kind = node.kind
        if kind == "assign":
            target = self.variable(name, node.parts[0])
            if target is not None:
                if node.value == "=":
                    self.value(name, (name, target), node.parts[1])
                elif node.value in ("+=", "-="):
                    self.uses[name, target].append(("over", [(1, node.parts[1])], name))
                    self.visit(name, node.parts[1])
                else:
                    self.uses[name, target].append(("bad",))
                    self.visit(name, node.parts[1])
                return
            # (a place of the data the state keeps: "object->script = script + 1u;")
            if node.value == "=" and bare(node.parts[0]).kind == "member" and self.kept(name, node.parts[1]):
                self.visit(name, node.parts[0])
                return
        if kind == "call" and called(node) == PLACE_OF and self.kept(name, node.parts[1]):
            return
        if kind in ("postfix", "unary") and node.value in ("++", "--") and self.variable(name, node.parts[0]):
            self.uses[name, self.variable(name, node.parts[0])].append(("over", [(1, number_at(1))], name))
            return
        if kind == "binary" and node.value == "-" and all(self.variable(name, part) for part in node.parts):
            # (how far one has gone from another: two of one list)
            one, other = ((name, self.variable(name, part)) for part in node.parts)
            for a, b in ((one, other), (other, one)):
                self.uses[a] += [("to", b), ("bytes",)]
            return
        if kind == "call" and called(node) in self.macros:
            struct, terms = self.macros[called(node)], self.terms(node.parts[1])
            base = self.variable(name, terms[0][1])
            if base is not None and len(node.parts) == 2:
                self.uses[name, base].append(("record", self.read_as(struct)))
                if struct in self.layouts:
                    self.uses[name, base].append(("bytes",))
                if len(terms) > 1:
                    self.uses[name, base].append(("over", terms[1:], name))
                    for _, term in terms[1:]:
                        self.visit(name, term)
                return
        if kind == "call" and called(node) in self.units:
            one = called(node)
            for place, part in enumerate(node.parts[1:]):
                kind = self.types[one][self.params[one][place]]
                if kind == (WORD, 1):
                    held, own = (one, "*" + self.params[one][place]), bare(part)
                    if own.kind == "unary" and own.value == "&" and self.types[name].get(bare(own.parts[0]).value) == (WORD, 0):
                        self.link((name, bare(own.parts[0]).value), held)
                    elif own.kind == "name" and self.types[name].get(own.value) == (WORD, 1):
                        self.link((name, "*" + own.value), held)
                    else:
                        self.uses[held].append(("bad",))
                        self.visit(name, part)
                    continue
                self.value(name, (one, self.params[one][place]) if kind == (WORD, 0) else None, part)
            return
        if pointed(node) and self.variable(name, node):
            self.uses[name, pointed(node)].append(("bad",))
            return
        if kind == "name" and self.types[name].get(node.value) == (WORD, 1):
            self.uses[name, "*" + node.value].append(("bad",))
            return
        if kind == "name" and (name, node.value) in self.uses:
            self.uses[name, node.value].append(("bad",))
            return
        for part in node.parts:
            self.visit(name, part)

    def kept(self, name, node):
        """'node' is a place of the data that is kept as a number: a list's pointer there; False where it is no variable's"""
        terms = self.terms(node)
        base = self.variable(name, terms[0][1]) if terms[0][0] > 0 else None
        if base is None:
            return False
        self.uses[name, base].append(("kept",))
        if len(terms) > 1:
            self.uses[name, base].append(("over", terms[1:], name))
            for _, term in terms[1:]:
                self.visit(name, term)
        return True

    def choose(self):
        self.collect()
        good = {}
        for (name, one), uses in self.uses.items():
            if uses and ("bad",) not in uses and not (name in self.given and one.lstrip("*") in self.params[name]) \
                    and (name in self.windowed or not self.chooses_bank(name) or self.always_there((name, one))
                         or self.seen_in_its_bank((name, one))):
                good[name, one] = None
        while True:
            # (the structure of each: by its own reads, else by what it is given to)
            for one in good:
                good[one] = None
            while True:
                more = False
                for one in good:
                    found = {use[1] for use in self.uses[one] if use[0] == "record"} \
                        | {good[use[1]] for use in self.uses[one] if use[0] == "to" and good.get(use[1])}
                    if not found and ("kept",) in self.uses[one]:
                        # (one that is only kept: what it was given)
                        found = {good[source[1]] for source in self.sources.get(one, ())
                                 if source[0] == "from" and good.get(source[1])}
                    new = found.pop() if len(found) == 1 else "" if found else None
                    if new is not None and good[one] is None:
                        good[one], more = new, True
                if not more:
                    break
            # (those that go on to other records, and those they come from)
            self.stepping = {one for one in good if any(use[0] in ("over", "bytes", "kept") for use in self.uses[one])}
            more = set(self.stepping)
            while more:
                more = {source[1] for one in more for source in self.sources.get(one, ())
                        if source[0] == "from"} - self.stepping
                self.stepping |= more
            bad = {one for one, struct in good.items() if not struct
                   or struct != BYTES and ("kept",) in self.uses[one]
                   or any(use[0] == "to" and good.get(use[1]) != struct
                          or use[0] == "record" and use[1] != struct
                          or use[0] == "over" and not self.whole(use[2], use[1], struct) for use in self.uses[one])}
            if not bad:
                break
            for one in bad:
                del good[one]
        self.pointers = good

    def always_there(self, one):
        """True if all a variable can hold is the address of data no bank hides"""
        seen, left = set(), [one]
        while left:
            one = left.pop()
            if one in seen:
                continue
            seen.add(one)
            for source in self.sources.get(one, ()):
                if source[0] == "from":
                    left.append(source[1])
                elif source[0] != "named" or source[1] not in self.fixed:
                    return False
            if one[1].lstrip("*") in self.params[one[0]] and one not in self.sources:
                return False
        return any(source[0] == "named" for one in seen for source in self.sources.get(one, ()))

    def seen_in_its_bank(self, one):
        """True if a variable is only read in the bank its value was taken in, and none of the data it can be of is named
        in the window: the name is of one bank's, and the bank chosen may be another. A variable a routine sets for its
        caller is not looked at"""
        if one not in self.banked or one in self.shared:
            return False
        seen, left = set(), [one]
        while left:
            one = left.pop()
            if one in seen:
                continue
            seen.add(one)
            for source in self.sources.get(one, ()):
                if source[0] == "from":
                    left.append(source[1])
                elif source[0] == "named" and source[1] not in self.fixed:
                    return False
        return True

    def chooses_bank(self, name):
        return any(node.kind == "call" and called(node) in self.selecting for statement in self.units[name].statements()
                   for one in statement.expressions for node in one.walk())

    # ---- how many records a number of bytes is ----

    def whole(self, name, terms, struct):
        return all(self.multiple(name, term, self.sizes[struct]) and self.reach(name, term) is not None for _, term in terms)

    def reach(self, name, node, asked=()):
        """(the least, the most) 'node' can be, as a number of 16 bits with a sign: None where it can be more, or its
        unsigned sum can go round"""
        node = bare(node)
        number = copies.number_of(node)
        if number is not None:
            return (number, number) if number <= 0x7FFF else None
        if node.kind == "cast" and node.value in WIDTHS:
            low, high = WIDTHS[node.value]
            inner = self.reach(name, node.parts[0], asked)
            if inner is not None and low <= inner[0] and inner[1] <= high:
                return inner
            return (low, high) if high <= 0x7FFF else None
        if node.kind == "binary":
            one, other = (self.reach(name, part, asked) for part in node.parts)
            if node.value == "|":
                if one is None or other is None or one[0] < 0 or other[0] < 0:
                    return None
                most = (1 << max(one[1], other[1]).bit_length()) - 1
                return (0, most) if most <= 0x7FFF else None
            if node.value == "&":
                known = [part[1] for part in (one, other) if part is not None and part[0] >= 0]
                return (0, min(known)) if known else None
            if one is None or other is None:
                return None
            if node.value in ("<<", "*"):
                if min(one[0], other[0]) < 0:
                    return None
                found = (one[0] << other[0], one[1] << min(other[1], 16)) if node.value == "<<" else \
                    (one[0] * other[0], one[1] * other[1])
            elif node.value in (">>", "/"):
                if one[0] < 0 or other[0] < (node.value == "/"):
                    return None
                found = (0, one[1])
            elif node.value == "+":
                found = one[0] + other[0], one[1] + other[1]
            elif node.value == "-":
                found = one[0] - other[1], one[1] - other[0]
            else:
                return None
            return found if 0 <= found[0] and found[1] <= 0x7FFF else None
        if node.kind == "member":
            types = self.fields.get(node.value.lstrip("->."), {"uint16_t"})
            return BYTE if types == {"uint8_t"} else SIGNED_BYTE if types == {"int8_t"} else None
        if node.kind == "index" and bare(node.parts[0]).kind == "name":
            kind = self.places.get(bare(node.parts[0]).value)
            return BYTE if kind == "uint8_t" else SIGNED_BYTE if kind == "int8_t" else None
        if node.kind == "call" and called(node) in self.macros:
            return BYTE if self.macros[called(node)] == "uint8_t" and called(node) not in self.words else None
        if node.kind == "name" and node.value in self.types[name]:
            kind, stars = self.types[name][node.value]
            if stars:
                return None
            if kind in WIDTHS and WIDTHS[kind][1] <= 0x7FFF:
                given = None if node.value in self.params[name] else self.given_to(name, node.value)
                numbers = [copies.number_of(bare(value)) for value in given or ()]
                return (min(numbers), max(numbers)) if numbers and None not in numbers else WIDTHS[kind]
            given = None if node.value in asked or node.value in self.params[name] else self.given_to(name, node.value)
            ranges = [self.reach(name, value, (*asked, node.value)) for value in given or ()]
            if ranges and None not in ranges:
                return min(one[0] for one in ranges), max(one[1] for one in ranges)
        return None

    def given_to(self, name, variable):
        """All that is put in a function's variable; None where some of it is no plain assignment"""
        given = []
        for statement in self.units[name].statements():
            given += [value for one, _, value in statement.names if one == variable and value is not None]
            for expression in statement.expressions:
                for part in expression.walk():
                    if part.kind in ("assign", "postfix", "unary") and bare(part.parts[0]).kind == "name" \
                            and bare(part.parts[0]).value == variable \
                            and (part.kind == "assign" or part.value in ("++", "--", "&")):
                        if part.kind != "assign" or part.value != "=":
                            return None
                        given.append(part.parts[1])
        return given

    def multiple(self, name, node, size, asked=()):
        """True if 'node' is a multiple of 'size', whatever its variables hold"""
        if size == 1:
            return True
        node = bare(node)
        number = copies.number_of(node)
        if number is not None:
            return number % size == 0
        two = size & (size - 1) == 0           # (what a byte or a word keeps of a multiple of a power of 2 is one)
        if node.kind == "cast":
            return two and size <= 256 and self.multiple(name, node.parts[0], size, asked)
        if node.kind == "binary":
            if node.value == "<<":
                count = copies.number_of(bare(node.parts[1]))
                return count is not None and two and (1 << count) % size == 0
            if node.value == "*":
                count = copies.number_of(bare(node.parts[1]))
                return count is not None and count % size == 0
            if node.value in STEPS:
                return all(self.multiple(name, part, size, asked) for part in node.parts)
            if node.value == "&":
                count = copies.number_of(bare(node.parts[1]))
                return count is not None and two and count % size == 0
            return False
        if node.kind == "name" and node.value not in asked and node.value in self.types[name] \
                and node.value not in self.params[name] and not self.types[name][node.value][1]:
            given = self.given_to(name, node.value)
            if given is None:
                return False
            return two and all(self.multiple(name, value, size, (*asked, node.value)) for value in given)
        return False

    def count(self, name, node, struct):
        """'node' bytes as a number of records"""
        node, size = bare(node), self.sizes[struct]
        number = copies.number_of(node)
        if number is not None:
            return Expression("number", f"{number // size}", [], 0, 0)
        if size == 1:
            return node
        if node.kind == "binary" and node.value == "*" and copies.number_of(bare(node.parts[1])) == size:
            return node.parts[0]
        if node.kind == "binary" and node.value == "<<" and 1 << copies.number_of(bare(node.parts[1])) == size:
            inner = bare(node.parts[0])
            if inner.kind == "name" and self.types[name].get(inner.value) == ("uint8_t", 0) \
                    or inner.kind == "binary" and inner.value == "&" and copies.number_of(bare(inner.parts[1])) is not None:
                return inner
        inner = node if node.kind in ("name", "cast", "member", "index", "call") else Expression("paren", None, [node], 0, 0)
        return Expression("binary", "/", [inner, Expression("number", str(size), [], 0, 0)], 0, 0)

    # ---- the C ----

    def address(self, name, node, struct, target=None):
        """The pointer the address 'node' is; 'target': the variable it is given to"""
        inner = bare(node)
        while inner.kind == "cast" and inner.value == WORD:
            inner = bare(inner.parts[0])
        if copies.number_of(inner) == 0:
            return name_of("NULL")
        if inner.kind == "name" and self.types[name].get(inner.value, (None, 0))[1]:
            return inner                    # (a rule's own pointer: it is one already)
        if inner.kind == "call" and called(inner) == PLACE_OF and struct.startswith("struct"):
            return Expression("call", None, [name_of(RECORD_AT), name_of(struct), self.inside(name, inner.parts[1])], 0, 0)
        if inner.kind == "ternary":
            return Expression("ternary", None, [self.inside(name, inner.parts[0]),
                                                *(self.address(name, part, struct, target) for part in inner.parts[1:])], 0, 0)
        terms = self.terms(inner)
        base, rest = terms[0][1], terms[1:]
        pointer = None
        if terms[0][0] > 0 and self.whole(name, rest, struct):
            if self.pointers.get((name, self.variable(name, base))) == struct:
                pointer = variable_of(self.variable(name, base))
            elif base.kind == "name" and NAMED.match(base.value):
                data = NAMED.match(base.value)[1]
                if data in self.places and self.typed.setdefault(data, struct) == struct:
                    pointer = name_of(data)
                    if rest or target in self.stepping:
                        self.whole_ones.add(data)
        if pointer is None and target in self.stepping:
            return Expression("call", None, [name_of(LIST_OF), name_of(struct), self.inside(name, inner)], 0, 0)
        if pointer is None:
            found = Expression("call", None, [name_of(self.macro_of[struct]), self.inside(name, inner)], 0, 0)
            return found if struct.startswith("struct") else Expression("unary", "&", [found], 0, 0)
        numbers = sum(sign * copies.number_of(bare(term)) for sign, term in rest if copies.number_of(bare(term)) is not None)
        others = [(sign, term) for sign, term in rest if copies.number_of(bare(term)) is None]
        named = base.kind == "name" and NAMED.match(base.value)
        for sign, term in others:
            count = self.count(name, self.inside(name, term), struct)
            if named and sign > 0 and len(others) == 1:
                pointer = Expression("unary", "&", [Expression("index", None, [pointer, count], 0, 0)], 0, 0)
            else:
                pointer = Expression("binary", "+" if sign > 0 else "-", [pointer, count], 0, 0)
        steps = numbers // self.sizes[struct]
        if steps and named and not others and steps > 0:
            return Expression("unary", "&", [Expression("index", None, [pointer, Expression(
                "number", str(steps), [], 0, 0)], 0, 0)], 0, 0)
        if steps:
            pointer = Expression("binary", "+" if steps > 0 else "-", [pointer, Expression(
                "number", str(abs(steps)), [], 0, 0)], 0, 0)
        return pointer

    def inside(self, name, node):
        """An expression with the pointers in it"""
        kind = node.kind
        if kind == "assign" and self.variable(name, node.parts[0]):
            struct = self.pointers.get((name, self.variable(name, node.parts[0])))
            if struct:
                own = self.variable(name, node.parts[0])
                target = variable_of(own)
                if node.value == "=":
                    given = self.address(name, node.parts[1], struct, (name, own))
                    if given.kind == "binary" and given.value in STEPS and given.parts[0].kind in ("name", "unary") \
                            and (pointed(given.parts[0]) or given.parts[0].value) == own:
                        return self.moved(target, given.value, given.parts[1])
                    return Expression("assign", "=", [target, given], 0, 0)
                return self.moved(target, node.value[0], self.count(name, self.inside(name, node.parts[1]), struct))
        if kind == "assign" and node.value == "=" and bare(node.parts[0]).kind == "member":
            place = self.place(name, node.parts[1])
            if place is not None:
                return Expression("assign", "=", [self.inside(name, node.parts[0]), place], 0, 0)
        if kind == "call" and called(node) == PLACE_OF:
            place = self.place(name, node.parts[1])
            if place is not None:
                return place
        if kind == "member" and node.value.startswith("->") and called(bare(node.parts[0])) in self.macros \
                and self.macros[called(bare(node.parts[0]))] in self.layouts:
            found = self.field(name, bare(node.parts[0]), node.value[2:])
            if found is not None:
                return found
        if kind == "binary" and node.value == "-" and all((name, self.variable(name, part)) in self.pointers for part in node.parts):
            size = self.sizes[self.pointers[name, self.variable(name, node.parts[0])]]
            far = Expression("cast", WORD, [Expression("paren", None, [node], 0, 0)], 0, 0)
            return far if size == 1 else Expression("binary", "*", [far, number_at(size)], 0, 0)
        if kind == "call" and called(node) in self.macros and len(node.parts) == 2 \
                and self.macros[called(node)] not in self.layouts:
            struct = self.macros[called(node)]
            before = copy.deepcopy(node.parts[1])
            pointer = self.address(name, node.parts[1], struct)
            if pointer.kind == "unary" and pointer.value == "&" and bare(pointer.parts[0]).kind == "call":
                return Expression("call", None, [node.parts[0], self.inside(name, before)], 0, 0)
            if called(node) in self.words:
                return Expression("call", None, [name_of(WORD_OF), pointer], 0, 0)
            if not struct.startswith("struct"):
                return self.value_at(pointer)
            if pointer.kind != "call":
                return one_term(pointer)
            return pointer
        if kind == "call" and called(node) in self.units:
            one = called(node)
            node.parts = [node.parts[0], *(
                self.address(name, part, self.pointers[one, self.params[one][place]], (one, self.params[one][place]))
                if self.pointers.get((one, self.params[one][place])) else self.inside(name, part)
                for place, part in enumerate(node.parts[1:]))]
            return node
        node.parts = [self.inside(name, part) for part in node.parts]
        if kind == "member" and node.value.startswith("->"):
            # "(&name[n])->field" is "name[n].field"
            inner = bare(node.parts[0])
            if inner.kind == "unary" and inner.value == "&" and bare(inner.parts[0]).kind == "index":
                return Expression("member", "." + node.value[2:], [bare(inner.parts[0])], 0, 0)
            if inner.kind == "binary" and inner.value == "+" and bare(inner.parts[0]).kind == "name" \
                    and (name, bare(inner.parts[0]).value) in self.pointers:
                return Expression("member", "." + node.value[2:], [Expression("index", None, inner.parts, 0, 0)], 0, 0)
        return node

    def place(self, name, node):
        """data_place() of the list's pointer 'node' is; None where it is none"""
        terms = self.terms(node)
        base = self.variable(name, terms[0][1]) if terms[0][0] > 0 else None
        struct = self.pointers.get((name, base)) if base else None
        if not struct:
            return None
        return Expression("call", None, [name_of(PLACE_OF), self.address(name, node, struct)], 0, 0)

    def field(self, name, call, field):
        """A field of a record that is a list of plain values; None where its address is still one"""
        element, fields = self.layouts[self.macros[called(call)]]
        terms = self.terms(call.parts[1])
        named = terms[0][1].kind == "name" and NAMED.match(terms[0][1].value)
        if not named and self.pointers.get((name, self.variable(name, terms[0][1]))) != element:
            return None
        if named and self.typed.get(named[1], element) != element:
            return None
        offset, kind = fields[field]
        at = Expression("binary", "+", [call.parts[1], number_at(offset)], 0, 0) if offset else call.parts[1]
        pointer = self.address(name, at, element)
        if named:
            self.whole_ones.add(named[1])
        found = Expression("call", None, [name_of(WORD_OF), pointer], 0, 0) if element == "uint8_t" and kind.endswith("int16_t") \
            else self.value_at(pointer)
        return found if kind in ("uint8_t", "uint16_t") else Expression("cast", kind, [found], 0, 0)

    @staticmethod
    def value_at(pointer):
        """The value a pointer to a plain one points at"""
        if pointer.kind == "unary" and pointer.value == "&":
            return pointer.parts[0]
        if pointer.kind == "binary" and pointer.value == "+":
            return Expression("index", None, [one_term(pointer.parts[0]), pointer.parts[1]], 0, 0)
        return Expression("unary", "*", [pointer if pointer.kind == "unary" else one_term(pointer)], 0, 0)

    @staticmethod
    def moved(target, mark, count):
        if copies.number_of(bare(count)) == 1:
            return Expression("postfix", mark * 2, [one_term(target)], 0, 0)
        return Expression("assign", mark + "=", [target, count], 0, 0)

    def rewrite(self, prototypes):
        changed = set()
        for name, unit in self.units.items():
            before = unit.text()
            for statement in unit.statements():
                if statement.kind == "declare":
                    statement.names = [(one, stars, value if value is None or (name, one) in self.pointers
                                        else self.inside(name, value)) for one, stars, value in statement.names]
                else:
                    statement.expressions = [self.inside(name, node) for node in statement.expressions]
            self.declare(name, unit)
            places = [place for place, one in enumerate(self.params[name])
                      if (name, one) in self.pointers or (name, "*" + one) in self.pointers]
            if places:
                prototypes = self.head(name, unit, places, prototypes)
            for one in [one for of, one in self.pointers if of == name and re.fullmatch(r"ignored16(?:_\d+)?", one)]:
                self.renamed(unit, one, one.replace("ignored16", "ignored_data"))
            if places or unit.text() != before:
                changed.add(name)
        return changed, prototypes

    def renamed(self, unit, old, new):
        """A variable no one reads, called after what it is now"""
        if new in self.types[unit.name]:
            raise SystemExit(f"RECORDS: {unit.name}: two variables {new}")
        for statement in unit.statements():
            statement.names = [(new if one == old else one, *rest) for one, *rest in statement.names]
            for node in (inner for one in statement.expressions for inner in one.walk()):
                if node.kind == "name" and node.value == old:
                    node.value = new

    def declare(self, name, unit):
        found = []
        for statement in unit.function.body:
            if statement.kind != "declare":
                found.append(statement)
                continue
            moved = [one for one in statement.names if (name, one[0]) in self.pointers]
            statement.names = [one for one in statement.names if one not in moved]
            statement.expressions = [value for _, _, value in statement.names if value is not None]
            if statement.names:
                found.append(statement)
            for one, _, value in moved:
                struct = self.pointers[name, one]
                new = Statement("declare", 0)
                new.type = f"const {struct}"
                new.names = [(one, 1, None if value is None else self.address(name, value, struct, (name, one)))]
                new.expressions = [given for _, _, given in new.names if given is not None]
                same = next((other for other in found if other.kind == "declare" and other.type == new.type), None)
                if same is None:
                    found.append(new)
                else:
                    same.names += new.names
                    same.expressions += new.expressions
        unit.function.body = found

    def head(self, name, unit, places, prototypes):
        old = unit.head.rstrip("\n").rsplit("\n", 1)[-1]
        start, words = re.match(r"^(.*)\(([^()]*)\)$", old).groups()
        words = words.split(", ")
        for place in places:
            one = self.params[name][place]
            stars = 1 if (name, one) in self.pointers else 2
            kind = f"const {self.pointers[name, one if stars == 1 else '*' + one]}"
            words[place] = f"{kind} {'*' * stars}{one}"
            _, _, *rest = unit.function.params[place]
            unit.function.params[place] = (kind, stars, *rest)
        new = f"{start}({', '.join(words)})"
        unit.set_head(old + "\n", new + "\n")
        if not any(old + ";" in one for one in prototypes):
            raise SystemExit(f"RECORDS: {name}: no prototype")
        return [one.replace(old + ";", new + ";") for one in prototypes]


def chooses(function, select, bank):
    """Takes "select(bank);" out of the function; how many there were"""
    gone = 0

    def without(statements):
        nonlocal gone
        left = []
        for statement in statements:
            node = bare(statement.expressions[0]) if statement.kind == "expression" else None
            if node is not None and node.kind == "call" and called(node) == select:
                if said(node.parts[1]) != bank:
                    raise SystemExit(f"RECORDS: {function.name}: chooses a bank that is not {bank}")
                gone += 1
                continue
            for part in ("body", "other"):
                inside = getattr(statement, part)
                if inside:
                    kept = without(inside)
                    if not kept:
                        raise SystemExit(f"RECORDS: {function.name}: nothing but a bank chosen in a branch")
                    setattr(statement, part, kept)
            left.append(statement)
        return left
    function.body = without(function.body)
    return gone


def record_texts(texts, prototypes, macros, words, sizes, places, given, fields, windowed=lambda key: False, fixed=(),
                 layouts=None, rules=None, bank=None, select="select_data_bank", report=print):
    """The C of the program ({key: C of a function}, its prototypes) with the records of its data by pointer, and {name of
    data: (type, whether it is read past its first record)} of what the game has to load by name for it"""
    units, keys, changed = {}, {}, set()
    Cursors.macros = macros
    cursors = 0
    for key, text in texts.items():
        unit = Unit(text)
        units[unit.name], keys[unit.name] = unit, key
        # (the profile's rules, {function: [as leftovers.py's]}: before anything else)
        for rule in (Rule(*one) for one in (rules or {}).get(unit.name, ())):
            if Rewriting(unit.function).apply(rule) != (rule.times or 1):
                raise SystemExit(f"RECORDS: {unit.name}: not what its rule says: {rule.old!r}")
            changed.add(unit.name)
        if any(macro + "(" in text for macro in macros):
            count = Cursors(unit.function).run()
            if count:
                cursors += count
                changed.add(unit.name)
                unit.tidy()
    if set(rules or ()) - set(units):
        raise SystemExit(f"RECORDS: no function named {', '.join(sorted(set(rules) - set(units)))}")
    records = Records(units, macros, words, sizes, places, given, fields, select,
                      {name for name, key in keys.items() if windowed(key)}, fixed, layouts, bank)
    records.choose()
    more, prototypes = records.rewrite(prototypes)
    changed |= more
    chosen = 0
    if bank:
        # (the runtime reads the bank in the game's own variable, 'bank': choosing it is setting that)
        for name, unit in units.items():
            gone = chooses(unit.function, select, bank)
            if gone:
                chosen += gone
                changed.add(name)
    for name in changed:
        units[name].tidy()
    new = {data: (struct, data in records.whole_ones) for data, struct in records.typed.items() if not places[data]}
    report(f"records:    {cursors} addresses a step into a record gone; {len(records.pointers)} variables and parameters are "
           f"pointers to one; {len(new)} records of the data by name"
           + (f"; {chosen} times the bank was chosen, gone" if bank else ""))
    return {key: units[one].text() if one in changed else texts[key] for one, key in keys.items()}, prototypes, new
