# license:BSD-3-Clause
# copyright-holders:Sebastian Toyos
"""
Name:        open_ram.py
Description: a last step over the C the decompiler has written: the work RAM's variables as the fields of one
             structure, and the variables that hold a record's address as pointers to it
Version:     0.1.0
Created:     29-12-2026
Modified:    30-12-2026
Author:      Sebastian Toyos

For a program whose work RAM the board keeps the other way round on a little-endian host (pointers.REVERSED). The C it
is given reaches the work RAM by address, "game_mode" a macro over 0x4800, "OBJECT(object)->flags" a structure at the
16-bit address 'object' holds. It writes

  - "ram.game_mode": 'ram' is the board's work RAM as a struct work_ram (Variables.declarations), laid out as the board
    has it, whose places with two uses are unions. An element of an array is ELEMENT(ram.player_controls, i), a
    variable's address ADDRESS(&ram.sound_queue), and the 16 bits from a byte into a variable on
    ACROSS16(ram.layer_a_scroll_x, 1): what depends on the host's byte order has a name;
  - "object->flags": a variable, a parameter or a result that holds a record's address is a pointer to it (Pointers).
    OBJECT(address) is the record at an address, where the code reads one from a link; ADDRESS(object) the address of a
    record, where it stores one or counts with it; AFTER(object, n) the record n places after it; OBJECT_NUMBER(n) one
    of the array the profile's STRUCT_ARRAYS gives.

Every address has a pointer and every pointer gives its address back (the game's support header), so which variables
become pointers is a matter of reading, never of what the program does: Pointers.choose takes the ones the code reads
records through, or hands to what does, unless it counts with them more than that.
"""
import re
from collections import Counter

from . import c_text
from . import pointers

RAM = "ram"                 # the work RAM's name in the C
STRUCT = "work_ram"         # its structure's
BIG_ENDIAN = "GAME_BIG_ENDIAN"
# the C of where the structure is, for a runtime that knows the memory by its places (the profile's RAM_PLACE; None:
# the runtime's work_ram_bytes())
BY_PLACE = None
IGNORED = re.compile(r"ignored\d*(?=_|$)")
WIDTHS = {8: "uint8_t", 16: "uint16_t", 32: "uint32_t"}


class OpenRamError(Exception):
    pass


# ---- the variables ----

class Field:
    def __init__(self, address, name, bits, signed, count, family):
        self.address, self.name, self.bits, self.signed, self.count = address, name, bits, signed, count
        self.families = {family}
        self.size = bits // 8 * (count or 1)
        self.record = None

    def declaration(self):
        kind = f"struct {self.record}" if self.record else WIDTHS[self.bits][1 if self.signed else 0:]
        return f"{kind} {self.name}" + (f"[{self.count}]" if self.count else "") + ";"


class Variables:
    """The work RAM's variables by name ('memory': memory.Memory), as fields of one structure"""

    def __init__(self, memory, areas, used):
        """'areas': the work RAM's (first address, end), then those of the stretches elsewhere on the board where the game
        keeps variables too: the structure has them one after another. 'used': the names the C uses (a place named after its address, unk_XXXX, that nothing uses is no field)"""
        self.areas = areas
        self.size = sum(end - start for start, end in areas)
        self.fields = {}
        for (address, item, family) in self.items(memory):
            if item.name.startswith("unk_") and item.name not in used:
                continue
            if item.indexed and item.count is None:
                raise OpenRamError(f"{item.name}: an array of the work RAM whose length symbols.txt does not say")
            known = self.fields.get(item.name)
            if known is None:
                self.fields[item.name] = Field(address, item.name, item.bits, item.signed,
                                               item.count if item.indexed else None, family)
            elif (known.address, known.bits, known.signed) != (address, item.bits, item.signed):
                raise OpenRamError(f"{item.name}: two places of the work RAM by one name")
            else:
                known.families.add(family)
        for struct, (first, count) in pointers.ARRAYS.items():
            name = f"{struct}s"
            if name in self.fields:
                raise OpenRamError(f"{name}: a variable named as the array of the {struct} records")
            self.fields[name] = Field(first, name, 8, False, count, None)
            self.fields[name].record = struct
            self.fields[name].size = count * pointers.STRUCTS[struct]

    @staticmethod
    def items(memory):
        for address, item in sorted(memory.variables.items()):
            yield address, item, None
        for (address, _), item in sorted(memory.overlays.items()):
            yield address, item, None
        for family, found in sorted(memory.scoped.items()):
            for address, item in sorted(found.items()):
                yield address, item, family
        for family, found in sorted(memory.scoped_overlays.items()):
            for (address, _), item in sorted(found.items()):
                yield address, item, family

    def place(self, field, forward):
        """Where a field starts in the host's structure"""
        offset = 0
        for start, end in self.areas:
            if start <= field.address and field.address + field.size <= end:
                offset += field.address - start
                return offset if forward else self.size - offset - field.size
            offset += end - start
        raise OpenRamError(f"{field.name}: {field.address:04X} is in none of the game's RAMs")

    def lines(self, forward):
        """The members of the structure in the board's order (forward), or the other way round"""
        pads = [0]

        def pad(size, indent):
            pads[0] += 1
            return f"{indent}uint8_t pad_{pads[0]}[0x{size:X}];"

        def member(field, indent):
            return f"{indent}{field.declaration()}    /* {field.address:04X} */"

        def view(fields, start, indent):
            """One use of the bytes from 'start' on: fields that do not overlap, in order"""
            if len(fields) == 1 and self.place(fields[0], forward) == start:
                return [member(fields[0], indent)]
            found, position = [f"{indent}struct", f"{indent}{{"], start
            for field in fields:
                place = self.place(field, forward)
                if place > position:
                    found.append(pad(place - position, indent + "\t"))
                found.append(member(field, indent + "\t"))
                position = place + field.size
            return found + [f"{indent}}};"]
        ordered = sorted(self.fields.values(), key=lambda field: (self.place(field, forward), -field.size, field.name))
        lines, position, at = [], 0, 0
        while at < len(ordered):
            start = self.place(ordered[at], forward)
            end, last = start + ordered[at].size, at + 1
            while last < len(ordered) and self.place(ordered[last], forward) < end:
                end = max(end, self.place(ordered[last], forward) + ordered[last].size)
                last += 1
            if start > position:
                lines.append(pad(start - position, "\t"))
            group, at, position = ordered[at:last], last, end
            if len(group) == 1:
                lines.append(member(group[0], "\t"))
                continue
            lines += ["\tunion", "\t{"]
            for title, fields in self.uses(group, forward):
                if title:
                    lines.append(f"\t\t/* {title} */")
                lines += view(fields, start, "\t\t")
            lines.append("\t};")
        if position < self.size:
            lines.append(pad(self.size - position, "\t"))
        return lines

    def uses(self, group, forward):
        """The fields of a place with several uses, by use: [(what the use is, [fields that do not overlap])]"""
        by_family = {}
        for field in group:
            by_family.setdefault(tuple(sorted(family or "" for family in field.families)), []).append(field)
        found = []
        for families, fields in sorted(by_family.items()):
            views = []
            for field in fields:
                place = self.place(field, forward)
                fitting = next((view for view in views
                                if self.place(view[-1], forward) + view[-1].size <= place), None)
                if fitting is None:
                    views.append([field])
                else:
                    fitting.append(field)
            title = ", ".join(family for family in families if family)
            found += [(title if not number else "", view) for number, view in enumerate(views)]
        return found

    def declarations(self):
        size = self.size
        names = [f"{start:04X}-{end - 1:04X}" for start, end in self.areas]
        if BY_PLACE:
            lines = [f"/* the game's variables and its objects, in the order of their places ({names[0]}); a pad is what no",
                     "   variable of its own is at. A little-endian computer has them the other way round (game/memory.h).",
                     "   Where the game gives some bytes several uses, each use is a member of a union, under the routines",
                     "   it is of */" if self.shared() else "   */"]
            said, place = f"struct {STRUCT} is the game's memory from its first variable on", BY_PLACE
        else:
            spare = f" and, after it, the spare RAM the game keeps variables in too ({', '.join(names[1:])})" \
                if names[1:] else ""
            lines = [f"/* the work RAM ({names[0]}){spare}, as",
                     "   the board has it: the game's variables and its objects. A host that is little",
                     "   endian keeps it the other way round (simpsons/machine.h). Where the game gives some bytes several "
                     "uses, each use",
                     "   is a member of a union, under the routines it is of */" if self.shared() else "   */"]
            said, place = f"struct {STRUCT} is the board's work RAM", "work_ram_bytes()"
        lines += ["#pragma pack(push, 1)", f"struct {STRUCT}", "{", f"#if {BIG_ENDIAN}"]
        lines += self.lines(True) + ["#else"] + self.lines(False) + ["#endif", "};", "#pragma pack(pop)", ""]
        lines += [f"_Static_assert(sizeof(struct {STRUCT}) == 0x{size:X}, \"{said}\");", "",
                  f"#define {RAM} (*(struct {STRUCT} *){place})"]
        for struct in pointers.ARRAYS:
            lines.append(f"#define {struct.upper()}_NUMBER(n) (&ELEMENT({RAM}.{struct}s, (n)))    "
                         "/* one of them, from 0 */")
        return lines

    def shared(self):
        return any(family for field in self.fields.values() for family in field.families)

    def checks(self):
        """C that does not compile where a variable is not at its place"""
        return [f"WORK_RAM_PLACE({field.name}, 0x{field.address:04X}u);"
                for field in sorted(self.fields.values(), key=lambda field: (field.address, field.name))]


# ---- the pointers ----

READ = 4    # what reading a record through a number costs, next to a conversion


def cut(wanted, unwanted, near, order):
    """The nodes that are best chosen: leaving one out costs what 'wanted' says of it, choosing it what 'unwanted' says,
    and each pair of 'near' ({node: [(other, cost)]}) with one of the two chosen its own cost (a minimum cut, by
    Dinic's algorithm). Of two choices that cost the same, the smaller one"""
    nodes = sorted(set(wanted) | {node for node in near}, key=order)
    # (only what is joined to a wanted one can be chosen)
    seen, waiting = set(), [node for node in nodes if wanted[node]]
    while waiting:
        node = waiting.pop()
        if node not in seen:
            seen.add(node)
            waiting += [other for other, _ in near.get(node, ()) if other not in seen]
    nodes = [node for node in nodes if node in seen]
    number = {node: index + 2 for index, node in enumerate(nodes)}
    start, end = 0, 1
    to, room, out = [], [], [[] for _ in range(len(nodes) + 2)]

    def join(one, other, forth, back):
        out[one].append(len(to))
        to.append(other)
        room.append(forth)
        out[other].append(len(to))
        to.append(one)
        room.append(back)
    for node in nodes:
        if wanted[node]:
            join(start, number[node], wanted[node], 0)
        if unwanted[node]:
            join(number[node], end, unwanted[node], 0)
        for other, cost in near.get(node, ()):
            if number[node] < number[other]:
                join(number[node], number[other], cost, cost)
    while True:
        level = [-1] * len(out)
        level[start] = 0
        waiting = [start]
        for node in waiting:
            for edge in out[node]:
                if room[edge] and level[to[edge]] < 0:
                    level[to[edge]] = level[node] + 1
                    waiting.append(to[edge])
        if level[end] < 0:
            return [node for node in nodes if level[number[node]] >= 0]
        left = [0] * len(out)
        path = []
        node = start
        while True:
            if node == end:
                least = min(room[edge] for edge in path)
                for edge in path:
                    room[edge] -= least
                    room[edge ^ 1] += least
                first = next(index for index, edge in enumerate(path) if not room[edge])
                node = to[path[first] ^ 1]
                del path[first:]
                continue
            while left[node] < len(out[node]):
                edge = out[node][left[node]]
                if room[edge] and level[to[edge]] == level[node] + 1:
                    break
                left[node] += 1
            else:
                if not path:
                    break
                node = to[path.pop() ^ 1]
                left[node] += 1
                continue
            path.append(edge)
            node = to[edge]


def bare(node):
    """'node' without the parentheses and the casts to 16 bits around it, which change no address"""
    while node.kind == "paren" or node.kind == "cast" and node.value == "uint16_t":
        node = node.parts[0]
    return node


def constant(node):
    node = bare(node)
    return int(node.value.rstrip("uUlL"), 0) if node.kind == "number" else None


class Unit:
    """A function's definition and what the step finds of its variables"""

    def __init__(self, key, text, function):
        self.key, self.text, self.function = key, text, function
        self.params = {name: position for position, (_, _, name, _, _) in enumerate(function.params)}
        self.kinds = {name: (kind, stars) for kind, stars, name, _, _ in function.params}
        self.declared = []
        for statement in self.statements():
            if statement.kind == "declare":
                for name, stars, _ in statement.names:
                    self.kinds[name] = (statement.type, stars)
                    self.declared.append(name)
        self.unread = set()    # the variables nothing reads: what calls leave in them is dropped

    def statements(self):
        for statement in self.function.body:
            yield from statement.walk()


class Pointers:
    """The records' addresses as pointers, over the C of the whole program: 'texts' {key: C of a function}"""

    def __init__(self, texts, variables, layouts, links):
        """'variables': Variables; 'layouts': pointers.Layouts;
        'links': {(structure, field): structure} the fields that hold a record's address"""
        self.structure = variables
        self.variables = variables.fields
        self.layouts = layouts
        self.structs = {struct.upper(): struct for struct in pointers.STRUCTS if struct not in pointers.ELEMENTS}
        # (the ones in the work RAM: the program's data stays read by its addresses)
        self.records = {name: struct for name, struct in self.structs.items()
                        if struct not in pointers.ROM_STRUCTS and struct not in pointers.BOARD_STRUCTS}
        self.links = {field: struct for field, struct in links.items() if struct in self.records.values()}
        self.tables = dict(pointers.RECORD_TABLES.values())    # {table of records: structure}
        self.arrays = {f"{struct.upper()}_ADDRESS": struct for struct in pointers.ARRAYS}
        self.units, self.by_name = [], {}
        for key, text in texts.items():
            for function in c_text.parse(text):
                unit = Unit(key, text, function)
                self.units.append(unit)
                self.by_name[re.sub(r"^\w+\((\w+)\)$", r"\1", function.name)] = unit
        self.parent, self.types = {}, {}
        self.counts = Counter()
        self.find_outputs()

    # ---- which variables are one: a variable and the parameter it is handed to by its address ----

    def find(self, key):
        while self.parent.get(key, key) != key:
            key = self.parent[key]
        return key

    def join(self, one, other):
        one, other = self.find(one), self.find(other)
        if one != other:
            self.parent[one] = other

    def handed(self, unit, node):
        """[(argument, the called function's unit, parameter)] of a call of the program's own functions"""
        called = self.by_name.get(node.parts[0].value) if node.parts[0].kind == "name" else None
        if called is None:
            return []
        if len(called.function.params) != len(node.parts) - 1:
            raise OpenRamError(f"{unit.function.name}: {called.function.name} with {len(node.parts) - 1} arguments")
        return [(argument, called, param[2]) for argument, param in zip(node.parts[1:], called.function.params)]

    @staticmethod
    def by_address(node):
        """The variable of "&name", or None"""
        taken = node.kind == "unary" and node.value == "&" and node.parts[0].kind == "name"
        return node.parts[0].value if taken else None

    def find_outputs(self):
        """The parameters a function only writes through ('pure', by unit and name), and the variables of each function
        that nothing reads"""
        reads = {}
        for unit in self.units:
            found = reads[unit] = Counter()
            calls = unit.calls = []
            for statement in unit.statements():
                for expression in statement.expressions:
                    skipped = set()
                    for node in expression.walk():
                        if node.kind == "assign" and node.value == "=":
                            target = node.parts[0]
                            if target.kind == "name" or target.kind == "unary" and target.value == "*":
                                skipped.add(id(target if target.kind == "name" else target.parts[0]))
                        if node.kind == "call":
                            calls.append(node)
                            for argument, called, param in self.handed(unit, node):
                                name = self.by_address(argument)
                                if name is not None:
                                    skipped.add(id(argument.parts[0]))
                                elif argument.kind == "name" and unit.kinds.get(argument.value, ("", 0))[1]:
                                    skipped.add(id(argument))
                    for node in expression.walk():
                        if node.kind == "name" and id(node) not in skipped:
                            found[node.value] += 1
        self.pure = {(unit, name) for unit in self.units for _, stars, name, _, _ in unit.function.params
                     if stars and not reads[unit][name]}
        changed = True
        while changed:
            changed = False
            for unit in self.units:
                for node in unit.calls:
                    for argument, called, param in self.handed(unit, node):
                        if argument.kind == "name" and (unit, argument.value) in self.pure \
                                and (called, param) not in self.pure:
                            self.pure.discard((unit, argument.value))
                            changed = True
        for unit in self.units:
            handed_in = {self.by_address(argument) for node in unit.calls
                         for argument, called, param in self.handed(unit, node) if (called, param) not in self.pure}
            unit.unread = {name for name in unit.declared if not reads[unit][name] and name not in handed_in}

    def always_sets(self, unit, param, asked=frozenset()):
        """Whether a function surely sets what its parameter 'param' points at, before it reads it: a statement of its
        body's first level assigns it, or hands the parameter on to one that does, and nothing before it names it,
        returns or jumps away"""
        if (unit, param) in asked:
            return False
        for statement in unit.function.body:
            node = statement.expressions[0] if statement.kind == "expression" else None
            names = sum(part.kind == "name" and part.value == param
                        for inner in statement.walk() for one in inner.expressions for part in one.walk())
            if node is not None and names == 1:
                if node.kind == "assign" and node.value == "=" and node.parts[0].kind == "unary" \
                        and node.parts[0].value == "*" and node.parts[0].parts[0].value == param:
                    return True
                if node.kind == "call" \
                        and any(self.always_sets(called, other, asked | {(unit, param)})
                                for argument, called, other in self.handed(unit, node)
                                if argument.kind == "name" and argument.value == param):
                    return True
            if names or any(inner.kind == "return" or inner.kind == "jump" and inner.value.startswith("goto")
                            for inner in statement.walk()):
                return False
        return False

    # ---- which ones are pointers ----

    def key_of(self, unit, node):
        """The variable a (bare) expression is, or the function whose result it is, as a key; or None"""
        node = bare(node)
        if node.kind == "name" and node.value in unit.kinds and not unit.kinds[node.value][1]:
            return (unit, node.value) if unit.kinds[node.value][0] == "uint16_t" else None
        if node.kind == "unary" and node.value == "*" and node.parts[0].kind == "name" \
                and unit.kinds.get(node.parts[0].value) == ("uint16_t", 1):
            return unit, node.parts[0].value
        if node.kind == "call" and node.parts[0].kind == "name":
            called = self.by_name.get(node.parts[0].value)
            if called is not None and called.function.type == "uint16_t":
                return called, None
        return None

    def link_of(self, node):
        """The structure whose address a (bare) expression is by what it is, not by what a variable holds: a link, a
        numbered record; or None"""
        node = bare(node)
        if node.kind == "call" and node.parts[0].value in self.arrays:
            return self.arrays[node.parts[0].value]
        if node.kind == "name" and node.value in self.variables:
            return self.links.get(("global", node.value))
        if node.kind == "member":
            return self.links.get(self.member_key(node))
        return None

    def moved(self, node, struct):
        """(expression, how many records) for a sum that is a number of whole records from an expression; or None"""
        node = bare(node)
        if node.kind != "binary" or node.value not in "+-":
            return None
        distance = constant(node.parts[1])
        size = pointers.STRUCTS[struct]
        if distance is None or distance % size:
            return None
        return node.parts[0], distance // size * (1 if node.value == "+" else -1)

    def choose(self):
        """The structure each variable, parameter and result points at (self.types, by its key's root)"""
        through, known, numbers = Counter(), Counter(), Counter()
        edges = []

        def flows(unit, target, node):
            """What 'node' holds goes to the variable 'target' (a key)"""
            source = self.key_of(unit, node)
            struct = self.link_of(node)
            inner = bare(node)
            if source is not None:
                edges.append((target, source))
            elif struct is not None:
                known[(target, struct)] += 1
            elif inner.kind == "ternary":
                flows(unit, target, inner.parts[1])
                flows(unit, target, inner.parts[2])
            else:
                for struct in set(self.records.values()):
                    found = self.moved(inner, struct)
                    if found is not None and self.key_of(unit, found[0]) is not None and struct in pointers.STRUCTS:
                        edges.append((target, self.key_of(unit, found[0])))
                        break
                else:
                    # (the address of the program's data: what it goes to is no record's, whatever else it holds)
                    data = inner.kind == "name" and inner.value.endswith("_ADDRESS")
                    numbers[target] += READ - 1 if data else 1

        def visit(unit, node, used):
            """'used': whether what holds 'node' has counted it already"""
            key = self.key_of(unit, node) if node.kind in ("name", "unary") else None
            if key is not None:
                if not used:
                    numbers[key] += 1
                return
            if node.kind == "paren" or node.kind == "cast" and node.value == "uint16_t":
                visit(unit, node.parts[0], used)
                return
            if node.kind == "call":
                struct = self.records.get(node.parts[0].value)
                if struct is not None:
                    base = node.parts[1]
                    found = self.moved(base, struct)
                    key = self.key_of(unit, found[0] if found is not None else base)
                    if key is not None:
                        through[(key, struct)] += 1
                    visit(unit, found[0] if found is not None else base, True)
                    return
                handed = self.handed(unit, node)
                for argument, called, param in handed:
                    kind, stars = called.kinds[param]
                    if kind != "uint16_t":
                        visit(unit, argument, False)
                        continue
                    if not stars:
                        flows(unit, (called, param), argument)
                        visit(unit, argument, True)
                        continue
                    name = self.by_address(argument)
                    if name is None and argument.kind == "name" and unit.kinds.get(argument.value, ("", 0))[1] == 1:
                        name = argument.value
                    if name is None:
                        raise OpenRamError(f"{unit.function.name}: an address handed on that is no variable's")
                    if name not in unit.unread:
                        self.join((unit, name), (called, param))
                if not handed:
                    for argument in node.parts[1:]:
                        visit(unit, argument, False)
                return
            if node.kind == "assign":
                left, right = node.parts
                key = self.key_of(unit, left)
                if key is not None and node.value == "=":
                    flows(unit, key, right)
                    visit(unit, right, True)
                    return
                if key is not None and node.value in ("+=", "-="):
                    distance = constant(right)
                    if distance is None or not any(distance % pointers.STRUCTS[struct] == 0
                                                   for struct in self.records.values() if through[(key, struct)]):
                        numbers[key] += 1
                    visit(unit, right, False)
                    return
                struct = self.links.get(self.member_key(left)) if node.value == "=" else None
                source = self.key_of(unit, right)
                if struct is not None and source is not None:
                    known[(source, struct)] += 1
                    visit(unit, left, False)
                    return
            if node.kind == "binary" and node.value in ("==", "!="):
                one, other = (self.key_of(unit, part) for part in node.parts)
                if one is not None and other is not None:
                    edges.append((one, other))
                    return
            for part in node.parts:
                visit(unit, part, False)
        for unit in self.units:
            for statement in unit.statements():
                if statement.kind == "declare":
                    for name, stars, value in statement.names:
                        if value is None or constant(value) == 0:
                            continue    # (what every variable starts at)
                        if (statement.type, stars) == ("uint16_t", 0):
                            flows(unit, (unit, name), value)
                            visit(unit, value, True)
                        else:
                            visit(unit, value, False)
                elif statement.kind == "return" and statement.expressions and unit.function.type == "uint16_t":
                    flows(unit, (unit, None), statement.expressions[0])
                    visit(unit, statement.expressions[0], True)
                else:
                    for expression in statement.expressions:
                        visit(unit, expression, False)
        # what each choice costs the reader: a variable read through that is no pointer names its record's macro at
        # every read; a pointer that takes a number, or gives one, is converted there. The cheapest choice is a cut
        reached, against = {}, Counter()
        for (key, struct), count in through.items():
            found = reached.setdefault(struct, Counter())
            found[self.find(key)] += READ * count
        for (key, struct), count in known.items():
            found = reached.setdefault(struct, Counter())
            found[self.find(key)] += count
        for key, count in numbers.items():
            against[self.find(key)] += count
        pairs = Counter()
        for one, other in edges:
            one, other = self.find(one), self.find(other)
            if one != other:
                pairs[(one, other) if self.order(one) < self.order(other) else (other, one)] += 1
        self.types = {}
        for struct in sorted(reached, key=lambda struct: (-sum(reached[struct].values()), struct)):
            # (where a variable is read through as two kinds of records, it is the one it is read as most)
            wanted, unwanted = Counter(), Counter(against)
            for root, count in reached[struct].items():
                if root not in self.types:
                    wanted[root] = count
            for other, counts in reached.items():
                if other != struct:
                    unwanted.update(counts)
            near = {}
            for (one, other), count in pairs.items():
                if one in self.types or other in self.types:
                    for root, taken in ((one, other), (other, one)):
                        if root not in self.types:
                            unwanted[root] += count    # (the other is a pointer to another kind)
                    continue
                near.setdefault(one, []).append((other, count))
                near.setdefault(other, []).append((one, count))
            for root in cut(wanted, unwanted, near, self.order):
                self.types[root] = struct

    def order(self, key):
        """An order of the variables that every run gives alike"""
        unit, name = key
        return unit.function.name, name or ""

    def member_key(self, node):
        """(structure, field) of an access to a record's field, with its view ("bear.phase"); or None"""
        node = bare(node)
        path = []
        while node.kind == "member" and node.value[0] == ".":
            path.append(node.value[1:])
            node = node.parts[0]
        if node.kind == "index" and node.parts[0].value in self.tables and path:
            return self.tables[node.parts[0].value], ".".join(reversed(path))
        if node.kind == "member" and node.parts[0].kind == "call":
            struct = self.structs.get(node.parts[0].parts[0].value)
            if struct is not None:
                return struct, ".".join([node.value[2:]] + path[::-1])
        return None

    def type_of(self, unit, name):
        """The structure a variable (or, for None, the result) points at; or None"""
        return self.types.get(self.find((unit, name)))

    # ---- the C with them ----

    def write(self):
        """{key: C}"""
        parts = {}
        for unit in self.units:
            parts.setdefault(unit.key, []).append(unit)
        found = {}
        for key, units in parts.items():
            text = units[0].text
            for unit in sorted(units, key=lambda unit: -unit.function.start):
                text = text[:unit.function.start] + Rewriter(self, unit).function() + text[unit.function.end:]
            found[key] = text
        return found

    def signature(self, unit, text, function):
        """[(start, end, C)] that turn the prototype or definition 'function' of 'text' into the unit's"""
        edits = []
        struct = self.type_of(unit, None) if function.type == "uint16_t" else None
        if struct is not None:
            # ("struct object *name(": the star with the name)
            start, end = function.type_place
            edits.append((start, end + 1, f"struct {struct} *"))
        for kind, stars, name, start, end in function.params:
            struct = self.type_of(unit, name) if kind == "uint16_t" else None
            if struct is not None:
                edits.append((start, end, f"struct {struct} *{'*' * stars}{name}"))
        return edits

    def prototype(self, text):
        """The prototype(s) of 'text' with the pointers"""
        edits = []
        for function in c_text.parse(text):
            unit = self.by_name.get(re.sub(r"^\w+\((\w+)\)$", r"\1", function.name))
            if unit is None:
                raise OpenRamError(f"{function.name}: a prototype of no function")
            if [param[2] for param in function.params] != [param[2] for param in unit.function.params]:
                raise OpenRamError(f"{function.name}: a prototype whose parameters are not its definition's")
            edits += self.signature(unit, text, function)
        return edited(text, 0, edits)


def linked(target):
    """The structure a target of symbols.txt's is the address of ("object", "object.bear"), or None"""
    if isinstance(target, tuple):
        target = target[0]
    struct = str(target).partition(".")[0]
    return struct if struct in pointers.STRUCTS else None


def links_of(names, layouts):
    """{(structure or "global", field or variable): structure} of what symbols.txt says holds a record's address"""
    found = {}
    for (struct, offset), target in names.targets.items():
        if struct == "global":
            name = names.variables.get(offset, (None,))[0]
        else:
            name = names.fields.get((struct, offset), (None,))[0]
        found[(struct, name)] = linked(target)
    for (struct, family, offset), target in names.scoped_targets.items():
        name = names.scoped.get((struct, family), {}).get(offset, (None,))[0]
        if name is not None:
            view = "" if struct == "global" else layouts.views[struct][family] + "."
            found[(struct, view + name)] = linked(target)
    return {key: struct for key, struct in found.items() if key[1] is not None and struct is not None}


def open_texts(texts, prototypes, memory, layouts, names, areas, level):
    """The C of the program ({key: C}, the lines of its prototypes) with the work RAM's variables as one structure and,
    where 'level' is "pointers", the records' addresses as pointers: (texts, prototypes, the Pointers)"""
    if level not in ("variables", "pointers"):
        raise OpenRamError(f"OPEN_RAM is \"variables\" or \"pointers\", not {level!r}")
    used = set(re.findall(r"\w+", "\n".join(texts.values())))
    program = Pointers(texts, Variables(memory, areas, used), layouts, links_of(names, layouts))
    if level == "pointers":
        program.choose()
    return program.write(), [program.prototype(line) for line in prototypes], program


def edited(text, base, edits):
    """'text', which starts at 'base', with [(start, end, new)] put in it"""
    for start, end, new in sorted(edits, reverse=True):
        text = text[:start - base] + new + text[end - base:]
    return text


class Rewriter:
    """The C of one function with the variables of the work RAM and the pointers"""

    def __init__(self, program, unit):
        self.program, self.unit, self.text = program, unit, unit.text
        # what calls leave in a variable nothing reads, where it is a record's address: {name: structure}
        self.extra = {}

    def slice(self, node, parts):
        """The text of 'node' with the ones of its 'parts' [(part, C)]"""
        return edited(self.text[node.start:node.end], node.start,
                      [(part.start, part.end, new) for part, new in parts])

    def note(self, what):
        self.program.counts[what] += 1

    def number(self, node):
        """The C of an expression as the number it is in the program: a record's address where it is a pointer"""
        text, struct = self.render(node)
        if struct is None:
            return text
        self.note("ADDRESS")
        return f"ADDRESS({text})"

    def pointer(self, node, struct):
        """The C of an expression as a pointer to a 'struct'"""
        text, found = self.render(node)
        if found == struct:
            return text
        inner = bare(node)
        moved = self.program.moved(inner, struct)
        if moved is not None:
            start, kind = self.render(bare(moved[0]))
            if kind == struct:
                return f"AFTER({start}, {moved[1]})" if moved[1] else start
        if inner.kind == "ternary":
            condition, one, other = inner.parts
            return self.slice(inner, [(condition, self.number(condition)), (one, self.pointer(one, struct)),
                                      (other, self.pointer(other, struct))])
        self.note(f"{struct.upper()} of " + ("a link" if self.program.link_of(inner) else
                                            "a constant" if constant(inner) is not None else "a number"))
        return f"{struct.upper()}({self.number(inner)})"

    @staticmethod
    def operand(text):
        """'text' where an operand goes: in parentheses unless it is one already"""
        return text if re.fullmatch(r"[\w.]+|\(\w+\)", text) else f"({text})"

    def render(self, node):
        """(C, the structure it points at or None)"""
        program = self.program
        if node.kind == "name":
            struct = program.type_of(self.unit, node.value) \
                if self.unit.kinds.get(node.value) == ("uint16_t", 0) else None
            if struct is not None:
                return node.value, struct
            if node.value not in self.unit.kinds:
                if node.value in program.variables:
                    return f"{RAM}.{node.value}", None
                stem = node.value[:-len("_ADDRESS")]
                if node.value.endswith("_ADDRESS") and stem in program.variables:
                    return f"ADDRESS(&{RAM}.{stem})", None
            return node.value, None
        if node.kind in ("number", "text"):
            return node.value, None
        if node.kind == "paren":
            text, struct = self.render(node.parts[0])
            return (text if re.fullmatch(r"\w+", text) and struct else f"({text})"), struct
        if node.kind == "call":
            return self.call(node)
        if node.kind == "member":
            base = node.parts[0]
            text, struct = self.render(base)
            if struct is not None:
                if text.startswith("*"):
                    text = f"({text})"
                return text + node.value, None
            return text + node.value, None
        if node.kind == "unary":
            operand = node.parts[0]
            if node.value == "*" and operand.kind == "name":
                struct = program.type_of(self.unit, operand.value) \
                    if self.unit.kinds.get(operand.value) == ("uint16_t", 1) else None
                return f"*{operand.value}", struct
            if node.value == "&":
                raise OpenRamError(f"{self.unit.function.name}: an address taken outside a call")
            if node.value in ("++", "--"):
                return self.step(node, operand), None
        if node.kind == "postfix":
            return self.step(node, node.parts[0]), None
        if node.kind == "cast" and node.value == "uint16_t":
            text, struct = self.render(node.parts[0])
            if struct is not None:
                return text, struct    # (an address is 16 bits already)
        if node.kind == "binary" and node.value in ("==", "!="):
            sides = [self.render(part) for part in node.parts]
            if sides[0][1] is not None and sides[0][1] == sides[1][1]:
                return self.slice(node, [(part, side[0]) for part, side in zip(node.parts, sides)]), None
        if node.kind == "ternary":
            sides = [self.render(part) for part in node.parts[1:]]
            if sides[0][1] is not None and sides[0][1] == sides[1][1]:
                return self.slice(node, [(node.parts[0], self.number(node.parts[0]))]
                                  + [(part, side[0]) for part, side in zip(node.parts[1:], sides)]), sides[0][1]
        if node.kind == "assign":
            return self.assignment(node), None
        return self.slice(node, [(part, self.number(part)) for part in node.parts]), None

    def step(self, node, operand):
        text, struct = self.render(operand)
        if struct is not None:
            one = "+" if node.value == "++" else "-"
            return f"{text} = {struct.upper()}({self.address(text)} {one} 1u)"
        return self.slice(node, [(operand, text)])

    def address(self, text):
        self.note("ADDRESS")
        return f"ADDRESS({text})"

    def assignment(self, node):
        left, right = node.parts
        text, struct = self.render(left)
        if struct is None:
            return self.slice(node, [(left, text), (right, self.number(right))])
        if node.value == "=":
            return self.slice(node, [(left, text), (right, self.pointer(right, struct))])
        distance, size = constant(right), pointers.STRUCTS[struct]
        if node.value in ("+=", "-=") and distance is not None and distance % size == 0:
            return f"{text} = AFTER({text}, {'-' if node.value == '-=' else ''}{distance // size})"
        self.note(f"{struct.upper()} of a number")
        return f"{text} = {struct.upper()}({self.address(text)} {node.value[:-1]} {self.operand(self.number(right))})"

    def call(self, node):
        program, name = self.program, node.parts[0].value
        struct = program.records.get(name)
        if struct is not None:
            return self.pointer(node.parts[1], struct), struct
        if name in program.arrays:
            return f"{program.arrays[name].upper()}_NUMBER({self.number(node.parts[1])})", program.arrays[name]
        if node.parts[0].kind == "name" and name in program.variables and name not in self.unit.kinds:
            return f"ELEMENT({RAM}.{name}, {self.number(node.parts[1])})", None
        if name == "AT16":
            return self.across(node), None
        if re.fullmatch(r"A[ST]\d+", name or ""):
            raise OpenRamError(f"{self.unit.function.name}: {name}, a part of a variable by the host's byte order")
        called = program.by_name.get(name)
        if called is None:
            return self.slice(node, [(part, self.number(part)) for part in node.parts[1:]]), None
        parts = []
        for argument, _, param in program.handed(self.unit, node):
            kind, stars = called.kinds[param]
            wanted = program.type_of(called, param) if kind == "uint16_t" else None
            if stars:
                parts.append((argument, self.output(argument, wanted)))
            else:
                parts.append((argument, self.number(argument) if wanted is None else self.pointer(argument, wanted)))
        return self.slice(node, parts), program.type_of(called, None) if called.function.type == "uint16_t" else None

    def output(self, argument, wanted):
        """The C of "&variable" for a parameter that points at one of 'wanted' (or at a number)"""
        name = self.program.by_address(argument)
        if name is None or name not in self.unit.unread:
            return self.text[argument.start:argument.end]
        if self.unit.kinds[name] != ("uint16_t", 0) or wanted is None:
            return f"&{name}"
        # (nothing reads it: a variable of the type the call wants, apart from the one other calls write numbers in)
        names = (IGNORED.sub(f"ignored_{wanted}", name),) if IGNORED.match(name) \
            else (f"{name}_{wanted}", f"unread_{name}", f"unread_{name}_{wanted}")
        own = next((own for own in names if own not in self.unit.kinds and self.extra.get(own, wanted) == wanted), None)
        if own is None:
            raise OpenRamError(f"{self.unit.function.name}: no name is free for '{name}', which nothing reads")
        self.extra[own] = wanted
        return f"&{own}"

    def across(self, node):
        """AT16(variable, offset), the 16 bits at an offset in the host's bytes, as ACROSS16(variable, byte): the same
        by the program's own order"""
        variable, offset = node.parts[1], node.parts[2]
        host = -constant(offset.parts[0]) if offset.kind == "unary" and offset.value == "-" else constant(offset)
        inner = bare(variable)
        bits = None
        if inner.kind == "name" and inner.value in self.program.variables:
            bits = self.program.variables[inner.value].bits
        else:
            found = self.program.member_key(inner)
            if found is not None:
                bits = self.field_bits(*found)
        if bits is None or host is None:
            raise OpenRamError(f"{self.unit.function.name}: 16 bits across what has no known width")
        return f"ACROSS16({self.number(variable)}, {bits // 8 - host - 2})"

    def field_bits(self, struct, path):
        layouts = self.program.layouts
        view, _, name = path.rpartition(".")
        if not view:
            return next((layouts.fields[struct][offset] for offset, found in layouts.names[struct].items()
                         if found == name), None)
        family = next(family for family, found in layouts.views[struct].items() if found == view)
        return next((bits for found, bits, _ in layouts.scoped[struct][family].values() if found == name), None)

    # ---- the function ----

    def function(self):
        unit, function = self.unit, self.unit.function
        edits = self.program.signature(unit, self.text, function)
        declarations = []
        for statement in unit.statements():
            if statement.kind == "declare":
                declarations.append(statement)
                continue
            for expression in statement.expressions:
                if statement.kind == "return" and function.type == "uint16_t" \
                        and self.program.type_of(unit, None) is not None:
                    new = self.pointer(expression, self.program.type_of(unit, None))
                elif statement.kind == "expression" or statement.kind == "for":
                    new = self.render(expression)[0]
                else:
                    new = self.number(expression)
                edits.append((expression.start, expression.end, new))
        unset = self.read_unset()
        for statement in declarations:
            edits.append((statement.start, statement.end, self.declaration(statement, unset)))
        if self.extra:
            first = function.body[0]
            lines = [f"struct {struct} *{name} = NULL;" for name, struct in sorted(self.extra.items())]
            edits.append((first.start, first.start, "\n\t".join(lines) + "\n\t"))
        return edited(self.text[function.start:function.end], function.start, edits)

    def declaration(self, statement, unset):
        """The C of a declaration, the pointers' after the others'"""
        indent = "\n" + "\t" * (statement.start - self.text.rfind("\n", 0, statement.start) - 1)
        plain, pointing = [], {}
        for name, stars, value in statement.names:
            struct = self.program.type_of(self.unit, name) if (statement.type, stars) == ("uint16_t", 0) else None
            if struct is None:
                plain.append("*" * stars + name + ("" if value is None else f" = {self.number(value)}"))
            elif value is not None and constant(value) != 0:
                pointing.setdefault(struct, []).append(f"*{name} = {self.pointer(value, struct)}")
            elif name in unset:
                self.note("start at 0")
                pointing.setdefault(struct, []).append(f"*{name} = {struct.upper()}(0u)")
            else:
                pointing.setdefault(struct, []).append(f"*{name} = NULL")
        lines = [f"{statement.type} {', '.join(plain)};"] if plain else []
        lines += [f"struct {struct} {', '.join(names)};" for struct, names in sorted(pointing.items())]
        return indent.join(lines)

    def read_unset(self):
        """The variables some way through the function reads (or hands to what may read them) before it sets them: they
        start as the record at 0, as the C before started them"""
        unit, program = self.unit, self.program
        watched = {name for name in unit.declared if unit.kinds[name] == ("uint16_t", 0)
                   and program.type_of(unit, name) is not None}
        found = set()

        def expression(node, known):
            """The variables set once 'node' is worked out, from 'known'"""
            if node.kind == "name":
                if node.value in watched and node.value not in known:
                    found.add(node.value)
                return known
            if node.kind == "assign" and node.parts[0].kind == "name" and node.value == "=":
                return expression(node.parts[1], known) | {node.parts[0].value}
            if node.kind == "ternary" or node.kind == "binary" and node.value in ("&&", "||"):
                after = expression(node.parts[0], known)
                for part in node.parts[1:]:
                    expression(part, after)
                return after
            if node.kind == "call":
                written = set()
                outputs = {id(argument): (called, param) for argument, called, param in program.handed(unit, node)}
                for argument in node.parts[1:]:
                    name = program.by_address(argument)
                    if name is None:
                        known = expression(argument, known)
                        continue
                    if name in watched and name not in known and outputs.get(id(argument)) not in program.pure \
                            and not self.always_written(node, name):
                        found.add(name)
                    written.add(name)
                # (a parameter only written through is not always written: what it leaves alone is still unset)
                return known | {name for name in written if name in known or self.always_written(node, name)}
            for part in node.parts:
                known = expression(part, known)
            return known

        def both(one, other):
            return other if one is None else one if other is None else one & other

        def block(statements, known, leave):
            """The variables set at the end of 'statements', None where they never get there; 'leave': what is set at
            each break out of the loop or switch they are in"""
            for statement in statements:
                if known is None and statement.kind != "case":
                    continue
                known = one(statement, known, leave)
            return known

        def one(statement, known, leave):
            kind = statement.kind
            if kind == "block":
                return block(statement.body, known, leave)
            if kind == "declare":
                for name, _, value in statement.names:
                    if value is not None and constant(value) != 0:
                        known = expression(value, known) | {name}
                return known
            if kind == "jump":
                if statement.value in ("break", "continue"):
                    if statement.value == "break":
                        leave.append(known)
                    return None
                return known if statement.value in (None, ";") else frozenset()
            if kind == "for":
                for inner in statement.other:
                    known = one(inner, known, leave)
                out = []
                if len(statement.expressions) == 2:
                    known = expression(statement.expressions[0], known)
                    out.append(known)
                after = block(statement.body, known, out)
                if statement.expressions and after is not None:
                    expression(statement.expressions[-1], after)
                known = None
                for way in out:
                    known = both(known, way)
                return known
            if kind == "do":
                out = []
                after = block(statement.body, known, out)
                # (a continue goes to the condition with what was set before the loop at least)
                after = expression(statement.expressions[0], known if after is None else after)
                for way in out:
                    after = both(after, way)
                return after
            for node in statement.expressions:
                known = expression(node, known)
            if kind == "return":
                return None
            if kind == "if":
                return both(block(statement.body, known, leave), block(statement.other, known, leave))
            if kind == "while":
                block(statement.body, known, [])
                return known
            if kind == "switch":
                out, inside = [], None
                braces = statement.body and statement.body[0].kind == "block"
                for inner in statement.body[0].body if braces else statement.body:
                    if inner.kind == "case":
                        inside = both(inside, known) if inside is not None else known
                    elif inside is not None:
                        inside = one(inner, inside, out)
                for way in out + [inside, known]:
                    if way is not None:
                        known = known & way
                return known
            return known
        block(unit.function.body, frozenset(), [])
        return found

    def always_written(self, node, name):
        """Whether a call surely sets the variable it is handed the address of"""
        return any(self.program.always_sets(called, param)
                   for argument, called, param in self.program.handed(self.unit, node)
                   if self.program.by_address(argument) == name)
