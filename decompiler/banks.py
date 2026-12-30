# license:BSD-3-Clause
# copyright-holders:Sebastian Toyos
"""
Name:        banks.py
Description: the data that depend on the bank chosen, with the bank said where they are read
Version:     0.1.0
Created:     30-12-2026
Modified:    30-12-2026
Author:      Sebastian Toyos

The program sees one bank of its data at a time, at the same places, and what a place there means is what a variable, the
bank chosen, happens to hold. The C read those data the same way: "HIT_BOX(object->hit_box)" asked the runtime, which asked
that variable. Here each read says by itself which data it means:

  Pointers    a table whose entries are places, each of them read as one thing, is a table of pointers to it:
              "PLAYER(player_records[n])" is "player_records[n]", and so are the variables and the parameters an entry or the
              table goes through ("scene_lists = block_scenes_a; ... scene_lists[n][area].bank"). The loader makes the
              pointers (parts.pointers: {table: (its key, which data, the type, whether others follow)}).
  Data        which data a read by a place is of, followed over the whole program (Flow): a function of the window has its
              own bank there whatever it calls; one that is always there has the one it chose, a number or what it read it
              from, or, where it chose none, its callers', if they all agree. "DATA_LIST(uint16_t, source)" is
              "LIST_OF(PALETTE_DATA, uint16_t, source)". What the flow cannot tell the rules do, with the reason; a read
              that neither says stops the generation.
  Answers     a routine that hands back a place every caller reads the same way, with the bank it left, hands back the
              pointer.
  Names       a bank chosen by its number is chosen by the name of its data: "ram.window_bank = PALETTE_DATA;". The state is
              compared with the original's, so the choices stay; no read asks for them.

The rules (plain_rules/banks.py):
  BANK         the program's variable that holds the bank
  DATA         {number: (name, what the bank has)}
  ALWAYS       {function: ((what a read's place starts with, ...), why)}: the data there is never of a bank
  OF           {(function, what the place starts with): (which data, why)}
  BESIDE       {(function, what the place starts with): (a pointer, why)}: the data that pointer is into
  HELD         {function: name}: the bank is chosen in several branches before one read: the variable that holds it
  WORDS        {word of the data that holds a table's place: the table}
  BELOW        {expression: (a number it never reaches, why)}: for an entry's distance worked out in a byte
  ROWS         {structure: (the type of its fields, the first one, why)}: a record that is a list of plain values
  NUMBERS      lines for the header, beside the names of DATA
"""
import re
from collections import defaultdict

from . import copies
from .c_text import Expression, Statement
from .copies import bare, number_of, said
from .leftovers import Unit
from .records import Banks, called, name_of, number_at, one_term

WORD, BYTE = "uint16_t", "uint8_t"
SIZES = {"uint8_t": 1, "int8_t": 1, "uint16_t": 2, "int16_t": 2, "uint32_t": 4, "int32_t": 4}
MACRO = re.compile(r"^#define (\w+)\(address\) \(?(\*?)\(const ([\w ]+?) \*\)data_record\(", re.M)
LIST, AT_WIDTH, FRAME = "DATA_LIST", {"TABLE8": 1, "TABLE16": 2}, "next_frame"
RECORD_OF, LIST_OF, BESIDE = "DATA_OF", "LIST_OF", "DATA_BESIDE"
ALWAYS = "DATA_ALWAYS_THERE"


class BankError(SystemExit):
    def __init__(self, what):
        super().__init__(f"BANKS: {what}")


def call(name, *given):
    return Expression("call", None, [name_of(name), *given], 0, 0)


def index(node, at):
    return Expression("index", None, [one_term(node), at], 0, 0)


def binary(mark, one, other):
    return Expression("binary", mark, [one, other], 0, 0)


def unsigned(node):
    """True for a sum the compiler works out without a sign: one of its terms is"""
    node = bare(node)
    if node.kind == "binary":
        return any(unsigned(part) for part in (node.parts[:1] if node.value in ("<<", ">>") else node.parts))
    return node.kind == "number" and str(node.value).lower().endswith("u") or node.kind == "cast" and node.value == "uint32_t"


def grouped(node):
    """'node' as an operand of a sum or a product"""
    return Expression("paren", None, [node], 0, 0) if node.kind in ("binary", "ternary", "assign") else node


class Tree:
    """Where each expression of a function is, to put another in its place"""

    def __init__(self, unit):
        self.unit, self.above, self.nodes = unit, {}, []
        for statement in unit.statements():
            if statement.kind == "declare":
                for number, (_, _, value) in enumerate(statement.names):
                    if value is not None:
                        self.enter(value, (statement, number))
            else:
                for number, value in enumerate(statement.expressions):
                    self.enter(value, (statement, number))

    def enter(self, node, above):
        self.above[id(node)] = above
        self.nodes.append(node)
        for number, part in enumerate(node.parts):
            self.enter(part, (node, number))

    def outside(self, node):
        """(what 'node' is a part of, parentheses left out; the part of it that is there)"""
        above = self.above[id(node)][0]
        while isinstance(above, Expression) and above.kind == "paren":
            node, above = above, self.above[id(above)][0]
        return above, node

    def put(self, node, new):
        above, number = self.above[id(node)]
        if isinstance(above, Expression):
            above.parts[number] = new
        elif above.kind == "declare":
            name, stars, _ = above.names[number]
            above.names[number] = (name, stars, new)
            above.expressions = [value for _, _, value in above.names if value is not None]
        else:
            above.expressions[number] = new
        self.above[id(new)] = (above, number)
        for place, part in enumerate(new.parts):
            self.above[id(part)] = (new, place)
        self.nodes.append(new)           # (kept, so that no other takes its id)
        self.unit.changed = True

    def calls(self, names):
        return [node for node in self.nodes if node.kind == "call" and called(node) in names and id(node) in self.above
                and self.there(node)]

    def there(self, node):
        """True if 'node' is still a part of the function"""
        while isinstance(node, Expression):
            above, number = self.above[id(node)]
            if isinstance(above, Expression):
                if above.parts[number] is not node:
                    return False
            else:
                return (above.names[number][2] if above.kind == "declare" else above.expressions[number]) is node
            node = above
        return True


def starts(node):
    """What a place starts with: "object->behaviour" of "object->behaviour + 0x28u\""""
    node = bare(node)
    while node.kind == "binary" and node.value in "+-":
        node = bare(node.parts[0])
    return node


# ---- which bank ----

class Marked(Banks):
    """records.py's flow of one function, with what each choice chose"""

    def __init__(self, function, bank, calls, leaving, units):
        super().__init__(function, bank, calls, leaving, units)
        self.choice = {}                 # the mark of a choice -> what was chosen

    def step(self, atom, state):
        found = super().step(atom, state)
        for node in self.expressions(atom):
            if node.kind == "assign" and node.value == "=" and said(node.parts[0]) == self.bank:
                self.choice["chosen", atom.index] = node.parts[1]
        return found

    @staticmethod
    def expressions(atom):
        statement = atom.statement
        given = [] if statement is None else list(statement.expressions)
        if statement is not None and statement.kind == "for" and statement.other:
            given += statement.other[0].expressions
        return [node for one in given for node in one.walk()]


class Flow:
    """The bank there at every read and every call of the program: marks {(function, id of the call's node): mark}"""

    def __init__(self, units, windowed, own, bank, reads):
        self.units, self.windowed, self.own, self.bank = units, windowed, own, bank
        self.calls = {name: [node for statement in unit.statements() for one in statement.expressions
                             for node in one.walk() if node.kind == "call"] for name, unit in units.items()}
        self.called = {name: {called(node) for node in nodes} for name, nodes in self.calls.items()}
        changing = {FRAME} | {name for name, unit in units.items() if self.assigns(unit, bank)}
        choosing = changing & set(units)
        if choosing & windowed:
            raise BankError(f"functions of the window choose a bank: {sorted(choosing & windowed)}")
        while True:
            more = changing | {name for name, some in self.called.items() if some & changing}
            if more == changing:
                break
            changing = more
        self.changing = changing
        self.ways, self.marks, self.sites, self.ends = {}, {}, defaultdict(set), {}
        known = set(units) | {FRAME}
        for name in units:
            if name in changing or name not in windowed and any(called(node) in reads or called(node) in units
                                                                for node in self.calls[name]):
                try:
                    self.ways[name] = Marked(units[name].function, bank, changing, {}, known)
                except copies.Unreadable as problem:
                    raise BankError(f"{name}: {problem}") from None
        leaving = {name: "entry" for name in changing & windowed}       # (its own bank is there when it comes back)
        while True:
            more = {}
            for name in changing & set(self.ways) - set(leaving):
                self.ways[name].leaving = leaving
                mark = self.ways[name].leaves()
                if mark:
                    more[name] = mark
            if not more:
                break
            leaving.update(more)
        for name, unit in units.items():
            if name in windowed:
                for one in self.called[name] & set(units):
                    self.sites[one].add(("number", own[name]))
            elif name in self.ways:
                self.ways[name].leaving = leaving
                self.follow(name, self.ways[name], reads)
        self.given = {node.value for unit in units.values() for statement in unit.statements()
                      for one in statement.expressions for node in self.values(one) if node.value in units}
        self.found = {}

    @staticmethod
    def values(node):
        """The names an expression has that it does not call"""
        if node.kind == "name":
            yield node
        for number, part in enumerate(node.parts):
            if number or node.kind != "call" or part.kind != "name":
                yield from Flow.values(part)

    @staticmethod
    def assigns(unit, target):
        return any(node.kind == "assign" and said(node.parts[0]) == target or node.kind in ("postfix", "unary")
                   and node.value in ("++", "--") and said(node.parts[0]) == target
                   for statement in unit.statements() for one in statement.expressions for node in one.walk())

    def follow(self, name, way, reads):
        states = way.states()
        self.ends[name] = {}
        for number, state in states.items():
            atom = way.way.atoms[number]
            after = way.step(atom, state)[0][0]
            if atom.statement is not None and atom.statement.kind == "return":
                self.ends[name][id(atom.statement)] = after
            for node in way.expressions(atom):
                if node.kind != "call" or called(node) not in reads and called(node) not in self.units:
                    continue
                inner = {called(part) for given in node.parts[1:] for part in given.walk() if part.kind == "call"}
                mark = after if inner & self.changing else state[0]
                self.marks[name, id(node)] = (mark, atom)
                if called(node) in self.units:
                    self.sites[called(node)].add(("from", name) if mark == "entry" else mark)

    def entry(self, name, seen=()):
        """The marks a function can find when it is called"""
        if name not in self.found:
            if name in seen:
                return set()
            if name in self.given or not self.sites[name]:
                return {("unknown", name)}
            marks = set()
            for mark in self.sites[name]:
                marks |= self.entry(mark[1], (*seen, name)) if mark[0] == "from" else {mark}
            if seen:
                return marks
            self.found[name] = marks
        return self.found[name]

    def data(self, name, mark, atom):
        """Which data are there: a number, an expression, or None"""
        if name in self.windowed:
            return self.own[name]
        if mark == "entry":
            marks = self.entry(name)
            mark = next(iter(marks)) if len(marks) == 1 else None
            return mark[1] if mark is not None and mark[0] == "number" else None
        if mark[0] == "number":
            return mark[1]
        if mark[0] == "chosen" and self.stands(name, mark, atom):
            return self.ways[name].choice[mark]
        return None

    def reached(self, name):
        found, pending = set(), [name]
        while pending:
            for one in self.called.get(pending.pop(), set()) - found:
                found.add(one)
                pending.append(one)
        return found

    def stands(self, name, mark, atom):
        """True if what was chosen says the same at 'atom': the variables in it are the ones it had, and nothing the
        function does or calls sets the field of the state it reads"""
        value, way = self.ways[name].choice[mark], self.ways[name]
        chosen = way.way.atoms[mark[1]]
        reached = copies.Reached(way.way)
        for node in value.walk():
            if node.kind == "name" and node.value in way.variables and reached.states[chosen.index] \
                    & reached.masks[node.value] != reached.states[atom.index] & reached.masks[node.value]:
                return False
            if node.kind == "call":
                return False
            if node.kind == "member" and said(node).startswith("ram."):
                if any(self.assigns(self.units[one], said(node)) for one in {name, *self.reached(name)} if one in self.units):
                    return False
            elif node.kind == "member":
                # (a pointer's: a record of the data, which nothing writes)
                pointer = said(node.parts[0])
                if not any(statement.kind == "declare" and statement.type.startswith("const")
                           and any(one == pointer and stars == 1 for one, stars, _ in statement.names)
                           for statement in self.units[name].function.body):
                    return False
                if self.pointer_moves(name, pointer):
                    return False
        return True

    def pointer_moves(self, name, pointer):
        """True if a pointer is given more than one value (the declaration's NULL is none)"""
        return sum(node.kind == "assign" and said(node.parts[0]) == pointer or node.kind in ("postfix", "unary")
                   and node.value in ("++", "--", "&") and said(node.parts[0]) == pointer
                   for statement in self.units[name].statements() for one in statement.expressions
                   for node in one.walk()) != 1


# ---- a multiple of a number, divided ----

class Numbers:
    """What the entry's distances of one function are multiples of"""

    def __init__(self, unit, below):
        self.look, self.below = unit.look(), below
        self.at, self.used = {}, set()
        for atom in self.look.way.atoms:
            for place, event in enumerate(atom.events):
                if event[0] == "use":
                    self.at[id(event[2].node)] = (atom.index, place)
        self.reaching = defaultdict(set)
        for definition, uses in self.look.reached.uses.items():
            for atom, place in uses:
                self.reaching[atom.index, place].add(definition)

    def multiple(self, node, size, seen=()):
        """True if the expression is a multiple of 'size', a power of 2 no bigger than what its casts leave"""
        node = bare(node)
        if size == 1:
            return True
        value = number_of(node)
        if value is not None:
            return value % size == 0
        if node.kind == "cast":
            return self.multiple(node.parts[0], size, seen)
        if node.kind == "binary" and node.value == "<<":
            count = number_of(node.parts[1])
            return count is not None and (1 << count) % size == 0
        if node.kind == "binary" and node.value in ("*", "&"):
            return any(self.multiple(part, size, seen) for part in node.parts)
        if node.kind == "binary" and node.value in ("+", "-", "|"):
            return all(self.multiple(part, size, seen) for part in node.parts)
        if node.kind == "name" and id(node) in self.at:
            given = self.reaching[self.at[id(node)]]
            return bool(given) and all(one in seen or self.given(one, size, (*seen, one)) for one in given)
        return False

    def given(self, definition, size, seen):
        atom, _ = self.look.reached.definitions[definition]
        node = bare(atom.statement.expressions[0]) if atom.statement is not None and atom.statement.kind == "expression" \
            else None
        if node is None or node.kind != "assign" or node.value not in ("=", "<<="):
            return False
        if node.value == "=":
            return self.multiple(node.parts[1], size, seen)
        count = number_of(node.parts[1])
        return count is not None and (1 << count) % size == 0

    def divided(self, node, size):
        """The expression over 'size', which it is a multiple of; None where that is not known"""
        inner = bare(node)
        if size == 1:
            return inner
        if size & size - 1 or not self.multiple(inner, size):
            return None
        value = number_of(inner)
        if value is not None:
            return number_at(value // size)
        if inner.kind == "binary" and inner.value in ("+", "-"):
            one, other = (self.divided(part, size) for part in inner.parts)
            return binary(inner.value, one, grouped(other) if inner.value == "-" else other)
        if inner.kind == "binary" and inner.value == "*":
            for number in (0, 1):
                value = number_of(inner.parts[number])
                if value is not None and value % size == 0:
                    rest = inner.parts[1 - number]
                    return rest if value == size else binary("*", *(
                        (rest, number_at(value // size)) if number else (number_at(value // size), rest)))
        if inner.kind == "cast" and inner.value == "int8_t":
            # ("(int8_t)(area << 2)": the byte does not go round where area is known to stay low)
            shifted = bare(inner.parts[0])
            if shifted.kind == "binary" and shifted.value == "<<" and 1 << (number_of(shifted.parts[1]) or 0) == size:
                least = self.below.get(said(shifted.parts[0]))
                if least is not None:
                    if least[0] * size > 0x80:
                        raise BankError(f"BELOW: {said(shifted.parts[0])}: {least[0]} is not low enough")
                    self.used.add(said(shifted.parts[0]))
                    return shifted.parts[0]
        return binary("/", grouped(inner), Expression("number", str(size), [], 0, 0))


# ---- the pass ----

class Program:
    def __init__(self, texts, prototypes, parts, rules):
        self.texts, self.prototypes, self.parts, self.rules = texts, prototypes, parts, rules
        self.keys, self.units = {}, {}
        for key, text in texts.items():
            unit = Unit(text)
            self.units[unit.name], self.keys[unit.name] = unit, key
        layouts = "\n".join(parts.layouts())
        self.sizes = {**SIZES, **{f"struct {name}": int(size, 0) for name, size in re.findall(
            r"_Static_assert\(sizeof\(struct (\w+)\) == (\w+),", layouts)}}
        self.macros = {name: (kind, bool(star)) for name, star, kind in MACRO.findall(layouts)}
        self.tables = {item.name: (key, item.bits, item.signed) for key, item in parts.named.tables.items() if item.indexed}
        # (and those records.py found by name: a list of words)
        keys = {name: key for key, name in sorted(parts.data_labels.items(), reverse=True)}
        self.tables.update({name: (keys[name], 16, False) for name, (kind, _) in parts.records.items() if kind == WORD})
        self.data_of = {}                # table's name -> its number of bank, None: always there
        for name, key in [*((name, key) for key, name in parts.data_labels.items()),
                          *((name, one[0]) for name, one in self.tables.items())]:
            self.data_of[name] = rules["bank_of"](key)
        self.own = {name: rules["bank_of"](key) for name, key in self.keys.items()}
        self.windowed = {name for name, one in self.own.items() if one is not None}
        self.reads = {*self.macros, LIST, *AT_WIDTH}
        self.names = {number: name for number, (name, _) in rules["DATA"].items()}
        self.used_rules, self.named = set(), set()
        self.trees, self.numbers, self.types = {}, {}, {}
        self.count = defaultdict(int)
        self.held = {}
        self.flow = Flow(self.units, self.windowed, self.own, rules["BANK"], self.reads)

    # -- tools --

    def tree(self, name):
        if name not in self.trees:
            self.trees[name] = Tree(self.units[name])
        return self.trees[name]

    def number(self, name):
        if name not in self.numbers:
            self.numbers[name] = Numbers(self.units[name], self.rules.get("BELOW", {}))
        return self.numbers[name]

    def variables(self, name):
        """{variable: (its type, its stars, its place among the parameters or None)}"""
        if name not in self.types:
            unit = self.units[name]
            found = {one: (kind, stars, place) for place, (kind, stars, one, *_) in enumerate(unit.function.params)}
            for statement in unit.statements():
                if statement.kind == "declare":
                    found.update({one: (statement.type, stars, None) for one, stars, _ in statement.names})
            self.types[name] = found
        return self.types[name]

    def data_name(self, number):
        if number not in self.names:
            raise BankError(f"DATA has no name for {number:02X}")
        self.named.add(number)
        return self.names[number]

    def read(self, node):
        """(the type a read reads, whether as a list, whether its value, the place) of a call of DATA_LIST or of a macro"""
        name = called(node)
        if name == LIST:
            return said(node.parts[1]), True, False, node.parts[2]
        kind, value = self.macros[name]
        return kind, False, value, node.parts[1]

    # -- the words that hold a table's place, the tables read by a distance --

    def words(self):
        """"DATA_LIST(uint16_t, zoom_steps_address[0])": the table is known by name"""
        rules = dict(self.rules.get("WORDS", {}))
        for name, unit in self.units.items():
            for word, table in rules.items():
                if word + "[0]" not in self.texts[self.keys[name]]:
                    continue
                tree, bits = self.tree(name), self.tables[table][1]
                for node in tree.calls({LIST, *self.macros}):
                    kind, many, value, place = self.read(node)
                    if said(starts(place)) != f"{word}[0]":
                        continue
                    place = bare(place)
                    size = self.sizes[kind]
                    if size * 8 != bits or place.kind == "binary" and said(bare(place.parts[0])) != f"{word}[0]" \
                            or place.kind == "binary" and place.value != "+":
                        raise BankError(f"{name}: {said(node)}: not as WORDS says")
                    at = self.number(name).divided(place.parts[1], size) if place.kind == "binary" else None
                    if place.kind == "binary" and at is None:
                        raise BankError(f"{name}: {said(node)}: no entry of {table}")
                    new = name_of(table) if many and at is None else \
                        index(name_of(table), at if at is not None else number_plain(0))
                    if many and at is not None:
                        new = Expression("unary", "&", [new], 0, 0)
                    tree.put(node, new)
                    self.count["words"] += 1
                    self.used_rules.add(("WORDS", word))
        # (the new nodes' own)
        self.trees = {name: tree for name, tree in self.trees.items() if not tree.unit.changed}

    def by_distance(self):
        """"TABLE8(speeds, n)": an element of the table, not a number of bytes into it"""
        for name in self.units:
            if not any(width + "(" in self.texts[self.keys[name]] for width in AT_WIDTH):
                continue
            tree = self.tree(name)
            for node in tree.calls(AT_WIDTH):
                table, at, size = said(node.parts[1]), bare(node.parts[2]), AT_WIDTH[called(node)]
                if at.kind == "cast" and at.value == WORD:
                    at = bare(at.parts[0])        # (a sum of ints, which goes round at 16 bits nowhere near ...)
                    if size == 1 and unsigned(at):
                        at = Expression("cast", "int16_t", [grouped(at)], 0, 0)     # (... or one the compiler has without sign)
                where = self.number(name).divided(at, size)
                if where is None:
                    raise BankError(f"{name}: {said(node)}: no entry of {table}")
                if table in self.tables and self.tables[table][1] == 8 * size:
                    new = index(name_of(table), where)
                    if self.tables[table][2]:
                        new = Expression("cast", f"uint{8 * size}_t", [new], 0, 0)
                else:
                    kind = f"uint{8 * size}_t"
                    data = self.data_of[table]
                    place = name_of(f"{table}_ADDRESS")
                    new = index(call(LIST, name_of(kind), place) if data is None
                                else call(LIST_OF, name_of(self.data_name(data)), name_of(kind), place), where)
                tree.put(node, new)
                self.count["by distance"] += 1

    # -- the tables of places --

    def pointers(self):
        candidates = {name for name, (_, bits, signed) in self.tables.items() if bits == 16 and not signed}
        where, given, callers = defaultdict(list), defaultdict(list), defaultdict(list)
        for name in self.units:
            text = self.texts[self.keys[name]]
            if not any(word in candidates for word in set(re.findall(r"\w+", text))) \
                    and not re.search(r"const uint16_t \*", text):
                continue
            for node in self.tree(name).nodes:
                if node.kind == "name" and node.value in candidates:
                    where[node.value].append((name, node))
        for name, nodes in self.flow.calls.items():
            for node in nodes:
                callers[called(node)].append((name, node))
        done, converted = set(), {}
        for table in sorted(where):
            if table not in done:
                group = Group(self, table, where, callers, candidates)
                done |= group.tables
                if group.problem is None:
                    converted[table] = group
                elif any(group.reads):
                    self.count["tables that stay places"] += 1
                    self.report.append(f"{', '.join(sorted(group.tables))}: {group.problem}")
        self.parts.pointers = {}
        for group in converted.values():
            group.rewrite()
            for table in group.tables:
                data = self.data_of[table]
                if data is None:
                    data = group.data
                self.parts.pointers[table] = (self.tables[table][0], ALWAYS if data is None else self.data_name(data),
                                              group.type, group.many)
            self.count["tables of pointers"] += len(group.tables)

    def retype(self, name, variables):
        """Declares variables of a function by another type: {variable: (type, stars)}"""
        unit, params = self.units[name], unit_params(self.units[name])
        moved = {one: how for one, how in variables.items() if one not in params}
        found = []
        for statement in unit.function.body:
            if statement.kind != "declare":
                found.append(statement)
                continue
            mine = [one for one in statement.names if one[0] in moved]
            statement.names = [one for one in statement.names if one[0] not in moved]
            statement.expressions = [value for _, _, value in statement.names if value is not None]
            if statement.names:
                found.append(statement)
            for one, _, value in mine:
                kind, stars = moved[one]
                same = next((other for other in found if other.kind == "declare" and other.type == kind), None)
                if same is None:
                    same = Statement("declare", 0)
                    same.type, same.names, same.expressions = kind, [], []
                    found.append(same)
                same.names.append((one, stars, None if value is None else name_of("NULL")))
                same.expressions = [value for _, _, value in same.names if value is not None]
        unit.function.body = found
        if set(variables) & set(params):
            old = unit.head.rstrip("\n").rsplit("\n", 1)[-1]
            new = old
            for one in set(variables) & set(params):
                kind, stars = variables[one]
                new, times = re.subn(rf"([(,] ?)(?:const )?(?:struct )?\w+ \**{one}(?=[,)])", rf"\g<1>{kind} {'*' * stars}{one}", new)
                if times != 1:
                    raise BankError(f"{name}: no parameter {one}")
                place = params.index(one)
                _, _, *rest = unit.function.params[place]
                unit.function.params[place] = (kind, stars, *rest)
            self.head(unit, old, new)
        unit.changed = True
        self.types.pop(name, None)

    def head(self, unit, old, new):
        unit.set_head(old + "\n", new + "\n")
        if not any(old + ";" in one for one in self.prototypes):
            raise BankError(f"{unit.name}: no prototype")
        self.prototypes = [one.replace(old + ";", new + ";") for one in self.prototypes]

    # -- what a routine hands back --

    def answers(self):
        """The routines whose result every caller reads the same way, as a place of the bank they left"""
        found, kinds = {}, {}
        for name, unit in self.units.items():
            if unit.function.type == WORD and not unit.function.stars and name in self.flow.changing \
                    and name not in self.windowed and name not in self.flow.given:
                found[name] = set()
        while True:
            gone = set()
            for name in found:
                kinds[name] = set()
            for name, nodes in self.flow.calls.items():
                for node in nodes:
                    if called(node) not in found:
                        continue
                    tree = self.tree(name)
                    above, inside = tree.outside(node)
                    if isinstance(above, Statement) and above.kind == "return" and name in found:
                        kinds[called(node)].add(("as", name))
                    elif isinstance(above, Expression) and called(above) in self.reads - set(AT_WIDTH) \
                            and bare(self.read(above)[3]) is bare(inside) and not self.read(above)[2]:
                        kinds[called(node)].add(self.read(above)[:2])
                    else:
                        gone.add(called(node))
            gone |= {name for name in found if not kinds[name] or any(one[0] == "as" and one[1] not in found
                                                                      for one in kinds[name])}
            if not gone:
                break
            found = {name: one for name, one in found.items() if name not in gone}
        while any(one[0] == "as" for name in found for one in kinds[name]):
            for name in found:
                kinds[name] = {two for one in kinds[name] for two in (kinds[one[1]] if one[0] == "as" else {one})
                               if two != ("as", name)}
        for name in found:
            if len(kinds[name]) != 1:
                raise BankError(f"{name}: its callers read what it hands back in several ways: {sorted(kinds[name])}")
            (kind, many), unit = next(iter(kinds[name])), self.units[name]
            tree = self.tree(name)
            for statement in list(unit.statements()):
                if statement.kind != "return":
                    continue
                value = statement.expressions[0]
                if called(bare(value)) in found:
                    continue
                atom = next(one for one in self.flow.ways[name].way.atoms if one.statement is statement)
                data = self.flow.data(name, self.flow.ends[name][id(statement)], atom)
                if data is None:
                    raise BankError(f"{name}: hands back a place of no known data")
                tree.put(value, call(LIST_OF if many else RECORD_OF, self.expression(data), name_of(kind), value))
            old = unit.head.rstrip("\n").rsplit("\n", 1)[-1]
            self.head(unit, old, old.replace(f"{WORD} {name}(", f"const {kind} *{name}("))
            unit.function.type, unit.function.stars = f"const {kind}", 1
            unit.changed = True
        for name, nodes in self.flow.calls.items():
            for node in nodes:
                if called(node) in found:
                    tree = self.tree(name)
                    above, _ = tree.outside(node)
                    if isinstance(above, Expression):
                        tree.put(above, node)
        self.count["results"] = len(found)

    def expression(self, data):
        return name_of(self.data_name(data)) if isinstance(data, int) else self.copy(data)

    @staticmethod
    def copy(node):
        return Expression(node.kind, node.value, [Program.copy(part) for part in node.parts], 0, 0)

    # -- the rest of the reads --

    def said_by(self, kind, name, start):
        """A rule for a read of a function, by what its place starts with"""
        rule = self.rules.get(kind, {}).get((name, start))
        if rule is not None:
            self.used_rules.add((kind, (name, start)))
        return rule

    def data(self):
        for name in self.units:
            if not any(node.kind == "call" and called(node) in self.reads for node in self.flow.calls[name]):
                continue
            tree = self.tree(name)
            for node in tree.calls({*self.macros, LIST}):
                kind, many, value, place = self.read(node)
                start = starts(place)
                if called(start) == "ADDRESS":
                    self.count["of the game's memory"] += 1
                    continue
                always = self.rules.get("ALWAYS", {}).get(name)
                if always is not None and any(said(start).startswith(one) for one in always[0]):
                    self.used_rules.add(("ALWAYS", name))
                    self.count["always there"] += 1
                    if value or not many:
                        continue
                    continue
                beside, of = self.said_by("BESIDE", name, said(start)), self.said_by("OF", name, said(start))
                if beside is not None:
                    new = call(BESIDE, name_of(beside[0]), name_of(kind), place)
                    self.count["beside"] += 1
                else:
                    if of is not None:
                        data = name_of(of[0])
                        self.count["by a rule"] += 1
                    else:
                        data = self.which(name, node)
                    new = call(LIST_OF if many else RECORD_OF, data, name_of(kind), place)
                    self.count["of its data"] += 1
                if value:
                    new = Expression("unary", "*", [new], 0, 0)
                    if tree.above[id(node)][0] is not None and isinstance(tree.above[id(node)][0], Expression) \
                            and tree.above[id(node)][0].kind in ("member", "index", "postfix"):
                        new = one_term(new)
                tree.put(node, new)

    def which(self, name, node):
        """The data of a read as the C says it"""
        if name in self.windowed:
            return self.expression(self.own[name])
        mark, atom = self.flow.marks.get((name, id(node)), (None, None))
        data = self.flow.data(name, mark, atom) if mark is not None else None
        if data is not None:
            return self.expression(data)
        if name in self.rules.get("HELD", {}):
            return self.hold(name, atom)
        raise BankError(f"{name}: {said(node)}: of which data?")

    def hold(self, name, atom):
        """The bank chosen in several branches, in a variable the read can say: "data = X; ram.window_bank = data;\""""
        self.used_rules.add(("HELD", name))
        variable, unit, way = self.rules["HELD"][name], self.units[name], self.flow.ways[name]
        # (the choices that get to the read: each way back from it ends in one)
        before, pending, seen = defaultdict(set), [atom], set()
        for one in way.way.atoms:
            for after in one.after:
                before[after.index].add(one)
        choices = {mark[1] for mark in way.choice}
        while pending:
            here = pending.pop()
            for one in before[here.index]:
                if one.index in seen:
                    continue
                seen.add(one.index)
                if one.index in choices:
                    continue
                if one is way.way.entry:
                    raise BankError(f"{name}: a read of data no branch chose")
                if any(node.kind == "call" and called(node) in self.flow.changing
                       and way.leaving.get(called(node)) != "entry" for node in way.expressions(one)):
                    raise BankError(f"{name}: a read of data something it calls chose")
                pending.append(one)
        if name not in self.held:
            if variable in self.variables(name):
                raise BankError(f"{name}: two variables {variable}")
            self.held[name] = variable
            declare = Statement("declare", 0)
            declare.type, declare.names = BYTE, [(variable, 0, number_plain(0))]
            declare.expressions = [declare.names[0][2]]
            same = next((one for one in unit.function.body if one.kind == "declare" and one.type == BYTE), None)
            if same is not None:
                same.names += declare.names
                same.expressions += declare.expressions
            else:
                unit.function.body.insert(0, declare)
            for statements in lists(unit.function.body):
                for place in range(len(statements) - 1, -1, -1):
                    statement = statements[place]
                    node = bare(statement.expressions[0]) if statement.kind == "expression" else None
                    if node is not None and node.kind == "assign" and said(node.parts[0]) == self.rules["BANK"]:
                        first = Statement("expression", 0)
                        first.expressions = [Expression("assign", "=", [name_of(variable), node.parts[1]], 0, 0)]
                        node.parts[1] = name_of(variable)
                        statements.insert(place, first)
            unit.changed = True
        return name_of(variable)

    # -- the names of the banks --

    def choices(self):
        for name, unit in self.units.items():
            if self.rules["BANK"] not in self.texts[self.keys[name]]:
                continue
            for statement in unit.statements():
                for one in statement.expressions:
                    for node in one.walk():
                        if node.kind == "assign" and node.value == "=" and said(node.parts[0]) == self.rules["BANK"]:
                            number = number_of(node.parts[1])
                            if number is not None:
                                node.parts[1] = name_of(self.data_name(number))
                                unit.changed = True
                                self.count["choices named"] += 1

    def run(self):
        self.report = []
        self.words()
        self.by_distance()
        self.pointers()
        for line in self.report:
            print("banks:      stays places: " + line)
        self.answers()
        self.data()
        self.choices()
        for kind in ("ALWAYS", "OF", "BESIDE", "HELD", "WORDS", "BELOW", "ROWS"):
            left = [one for one in self.rules.get(kind, {}) if (kind, one) not in self.used_rules
                    and not (kind == "BELOW" and any(one in number.used for number in self.numbers.values()))]
            if left:
                raise BankError(f"{kind}: no read is as this rule says: {left}")
        changed = {self.keys[name]: unit for name, unit in self.units.items() if unit.changed}
        for unit in changed.values():
            unit.tidy()
        lines = [f"#define {name} 0x{number:02X}u    /* {what} */" for number, (name, what)
                 in sorted(self.rules["DATA"].items()) if number in self.named]
        self.parts.numbers = [*self.parts.numbers, "/* the program's data by the bank they are in (DATA_OF, LIST_OF) */",
                              *lines, *self.rules.get("NUMBERS", ())]
        print("banks:      " + "; ".join(f"{count} {what}" for what, count in self.count.items()))
        return {key: changed[key].text() if key in changed else text for key, text in self.texts.items()}, self.prototypes


def number_plain(value):
    return Expression("number", str(value), [], 0, 0)


def unit_params(unit):
    return [one[2] for one in unit.function.params]


def lists(statements):
    """Every list of statements that follow one another"""
    yield statements
    for statement in statements:
        for inside in (statement.body, statement.other):
            if inside:
                yield from lists(inside)


class Group:
    """The tables of places that go through the same variables, and everything read with their entries"""

    def __init__(self, program, table, where, callers, candidates):
        self.program, self.where, self.callers, self.candidates = program, where, callers, candidates
        self.tables, self.lists, self.entries = set(), set(), set()     # (the tables; the variables that hold one, an entry)
        self.reads, self.problem, self.type, self.many, self.data = [], None, None, False, None
        self.rows = set()                # (the reads of a record that is a list of plain values)
        pending = [("table", table)]
        self.pending = pending
        while pending and self.problem is None:
            kind, one = pending.pop()
            if kind == "table" and one not in self.tables:
                self.tables.add(one)
                for name, node in where[one]:
                    self.table_use(name, node)
            elif kind == "list" and one not in self.lists:
                self.lists.add(one)
                self.list_variable(*one)
            elif kind == "entry" and one not in self.entries:
                self.entries.add(one)
                self.entry_variable(*one)
        if self.problem is None:
            self.agree()

    def fail(self, name, node, why="another use"):
        if self.problem is None:
            above = node if isinstance(node, Expression) else None
            self.problem = f"{why} in {name}" + (f": {said(above)}" if above is not None else "")

    def table_use(self, name, node):
        """A use of a table's name, or of a variable that holds one"""
        tree = self.program.tree(name)
        above, inside = tree.outside(node)
        if isinstance(above, Expression) and above.kind == "index" and above.parts[0] is inside:
            return self.entry_use(name, above)
        if isinstance(above, Expression) and above.kind == "assign" and above.value == "=" and above.parts[1] is inside \
                and bare(above.parts[0]).kind == "name":
            target = bare(above.parts[0]).value
            if self.program.variables(name).get(target, (None,))[:2] == ("const " + WORD, 1):
                return self.pending.append(("list", (name, target)))
        if isinstance(above, Expression) and above.kind == "call" and called(above) in self.program.units:
            unit = self.program.units[called(above)]
            kind, stars, one, *_ = unit.function.params[above.parts.index(inside) - 1]
            if (kind, stars) == ("const " + WORD, 1):
                return self.pending.append(("list", (unit.name, one)))
        return self.fail(name, above if isinstance(above, Expression) else node)

    def list_variable(self, name, variable):
        tree = self.program.tree(name)
        place = self.program.variables(name)[variable][2]
        if place is not None:
            for caller, node in self.callers[name]:
                self.takes(caller, node.parts[place + 1])
        for node in tree.nodes:
            if node.kind != "name" or node.value != variable:
                continue
            above, inside = tree.outside(node)
            if isinstance(above, Expression) and above.kind == "assign" and above.parts[0] is inside:
                if above.value != "=":
                    self.fail(name, above)
                else:
                    self.takes(name, above.parts[1])
            else:
                self.table_use(name, node)

    def takes(self, name, node):
        """What a variable that holds a table is given"""
        value = bare(node)
        if value.kind == "name" and value.value in self.candidates:
            self.pending.append(("table", value.value))
        elif value.kind == "name" and self.program.variables(name).get(value.value, (None,))[:2] == ("const " + WORD, 1):
            self.pending.append(("list", (name, value.value)))
        else:
            self.fail(name, node)

    def entry_use(self, name, node):
        """A use of an entry: "table[n]", or a variable that holds one"""
        tree = self.program.tree(name)
        above, inside = tree.outside(node)
        distance = None
        if isinstance(above, Expression) and above.kind == "binary" and above.value == "+" and above.parts[0] is inside:
            distance = above.parts[1]
            above, inside = tree.outside(above)
        if isinstance(above, Expression) and above.kind == "call" and called(above) in self.program.reads - set(AT_WIDTH) \
                and above.parts[-1] is inside:
            return self.reads.append((name, above, node, distance))
        if distance is None and isinstance(above, Expression) and above.kind == "assign" and above.value == "=" \
                and above.parts[1] is inside and bare(above.parts[0]).kind == "name":
            target = bare(above.parts[0]).value
            if self.program.variables(name).get(target, (None,)) == (WORD, 0, None):
                return self.pending.append(("entry", (name, target)))
        return self.fail(name, above if isinstance(above, Expression) else node)

    def entry_variable(self, name, variable):
        tree = self.program.tree(name)
        for node in tree.nodes:
            if node.kind != "name" or node.value != variable:
                continue
            above, inside = tree.outside(node)
            if isinstance(above, Expression) and above.kind == "assign" and above.parts[0] is inside:
                value = bare(above.parts[1])
                if above.value != "=" or value.kind != "index":
                    self.fail(name, above)
                else:
                    self.takes(name, value.parts[0])
            else:
                self.entry_use(name, node)

    def agree(self):
        """What every entry is the place of, or why it is not one thing"""
        program, kinds, data = self.program, set(), set()
        self.ats = []
        for name, node, _, distance in self.reads:
            kind, many, _, _ = program.read(node)
            row = program.rules.get("ROWS", {}).get(kind)
            above = program.tree(name).outside(node)[0]
            if row is not None and isinstance(above, Expression) and above.kind == "member" and above.value == "->" + row[1]:
                program.used_rules.add(("ROWS", kind))
                kind, many = row[0], True
                self.rows.add(id(node))
            kinds.add(kind)
            self.many = self.many or many or distance is not None
            at = None
            if distance is not None:
                at = program.number(name).divided(distance, program.sizes[kind])
                if at is None:
                    return self.fail(name, node, f"no whole number of {kind}")
            self.ats.append(at)
            mark, atom = program.flow.marks.get((name, id(node)), (None, None))
            found = program.own[name] if name in program.windowed else \
                program.flow.data(name, mark, atom) if mark is not None else None
            data.add(found if isinstance(found, int) else None)
        if len(kinds) != 1:
            self.problem = "read as " + " and as ".join(sorted(kinds)) if kinds else "nothing reads its entries"
            return None
        self.type = kinds.pop()
        self.data = data.pop() if len(data) == 1 else None
        return None

    def rewrite(self):
        program = self.program
        for (name, node, entry, _), at in zip(self.reads, self.ats):
            _, many, value, _ = program.read(node)
            tree = program.tree(name)
            above, number = tree.above[id(node)]
            if id(node) in self.rows:
                tree.put(tree.outside(node)[0], index(entry, at if at is not None else number_plain(0)))
                continue
            if many and at is None:
                new = entry
            elif many:
                new = binary("+", entry, at)
                if isinstance(above, Expression) and above.kind in ("index", "member", "unary", "postfix"):
                    new = one_term(new)
            elif value:
                new = Expression("unary", "*", [entry], 0, 0) if at is None else index(entry, at)
            elif at is None:
                new = entry
            elif isinstance(above, Expression) and above.kind == "member" and above.value.startswith("->"):
                tree.put(above, Expression("member", "." + above.value[2:], [index(entry, at)], 0, 0))
                continue
            else:
                new = Expression("unary", "&", [index(entry, at)], 0, 0)
            tree.put(node, new)
        for variables, stars in ((self.lists, 2), (self.entries, 1)):
            for name in {name for name, _ in variables}:
                program.retype(name, {one: (f"const {self.type}", stars) for of, one in variables if of == name})
        program.count["reads of an entry"] += len(self.reads)


def tidy(texts, prototypes, parts, opened, said):
    """The program's C and prototypes ({entry: text}), changed; see plainer.py"""
    return Program(texts, prototypes, parts, said).run()
