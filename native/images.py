"""
Name:        images.py
Description: the C of the memory's map: the structures and the variables, the data the game loads by name, and, for the tests
             alone, where the original has each thing
Version:     0.1.0
Created:     25-12-2026
Modified:    27-12-2026
Author:      Sebastian Toyos

header() is memory.h; data() is data.c, the program's tables, each by the name of the piece of the assets it comes from, or
tables_by_name(), when they come by their own names;
state() is the tests' own: the place of every variable in the original's memory, with which they make that memory again from
the C's variables and compare it.
"""
import re
from dataclasses import replace

from . import tree
from .memory import WHOLE, is_code, is_colour, is_digits, is_letter, is_traits
from .places import type_of

ROUTINES = {"~": "GAME_ROUTINE_DISTANCE"}
KINDS = {"&": "GAME_LINK", "@": "GAME_SHARED_LINK", "^": "GAME_DATA_LINK", "?": "GAME_EITHER_LINK", "*": "GAME_POINTER", "!": "GAME_BUS_POINTER", "~": "GAME_DISTANCE", "-": "GAME_OFFSET", ">": "GAME_NEXT",
         "+": "GAME_LAYER_PICTURE"}


def declared(cell, name=None):
    """A cell as C declares it"""
    kind = type_of(cell.type)
    return f"{tree.type_text(kind)}{'' if kind.stars else ' '}{name or cell.name}{f'[{count(cell.count + cell.past)}]' if cell.count else ''}"


def count(number):
    return str(number)


def compared(cells):
    """The cells the tests compare: not those that have something of an 'extern' table as the original's chip took it"""
    return [cell for cell in cells if cell.type[0] != "ptr" or cell.type[3][0] not in "%="]


def inner(kind):
    """The record a type has in it (not one it points to), or None"""
    return kind[1] if kind[0] == "struct" else None


def of_times(cell):
    """How a cell's shape says that the original has so many times the C's number, and so much more; "" when it has the same"""
    if is_letter(cell.type):
        return f"0x{cell.more:X}" if cell.more else ""
    return f"0x{cell.more:X}{cell.times | (0x8000 if cell.type[2] else 0):04X}" if (cell.times, cell.more) != (1, 0) else ""


class Images:
    def __init__(self, memory, program, folder, others=()):
        """'folder' has the first stage's C, 'others' are the maps of the game's other programs: a name two of them have is each one's own"""
        self.memory, self.program = memory, program
        # (the switches with a call for each function there may be a pointer to; those of a function by hand are in its first C)
        switched = {name for path in sorted(folder.rglob("*.c")) for name, called in
                    re.findall(r"\bcase (\w+)_ADDRESS:\s+(\w+)\(", path.read_text(encoding="utf-8")) if name == called and name in program.functions}
        pointed = {program.symbols.addresses[name + "_ADDRESS"] & 0xFFFFFFFF: name for name in switched}
        self.routines = sorted({**pointed, **program.typed.places.pointed}.items())     # [(address, name)] of those functions
        self.shared = {name for name, one in memory.memories.items() if name == "shared"}
        for record in memory.memories.values():
            # (what only another program's functions see is that one's; what the C alone has is everybody's)
            record.over = [one for one in record.over if one[0].aside or any(name in program.functions for name in one[1])]
        theirs = [cell.name for other in others for cell in other.data.cells + [one for record in other.memories.values() for one, _ in record.over]]
        self.tables = sorted(self.named(memory.data) + [cell for cell, _ in memory.data.over], key=lambda cell: cell.place)
        self.outside = [cell for cell in self.tables if self.is_outside(cell)]      # (the runtime's own)
        self.tables = [cell for cell in self.tables if not self.is_outside(cell)]
        self.clash = {cell.name for cell in self.tables if cell.name in theirs}

    def is_outside(self, cell):
        return cell.type[0] == "struct" and self.memory.records[cell.type[1]].extern

    def is_made(self, kind):
        return kind[0] == "struct" and self.memory.records[kind[1]].made

    # ---- the records ----

    def reached(self, records, names=(), overs=True):
        """The records of some memories, and then those of the names, each after the ones it has in it; without 'overs', not those
        that only a program's own variables, in the place of others, are of or lead to"""
        found = []

        def visit(name):
            name = WHOLE.get(name, name)
            if name in found:
                return
            for cell in self.memory.records[name].cells + [one for one, _ in self.memory.records[name].over]:
                if inner(cell.type):
                    visit(inner(cell.type))
            found.append(name)

        def pointed(kind):
            while kind[0] == "ptr":
                kind = kind[1]
            return kind[1] if kind[0] == "struct" else None
        work, seen = list(records), set()
        while work:
            record = work.pop(0)
            for cell in record.cells + [one for one, _ in record.over if overs or record.base is None]:
                name = pointed(cell.type)
                name = WHOLE.get(name, name)
                if name and name not in seen:
                    seen.add(name)
                    if name not in self.memory.records:
                        raise SystemExit(f"the memory's map has no struct {name}")
                    visit(name)
                    work.append(self.memory.records[name])
        for name in names:
            visit(name)
        return found

    def typedefs(self, records):
        """The types of the functions the records' cells point to"""
        cells = [cell for record in records + [self.memory.records[name] for name in self.reached(records)]
                 for cell in record.cells + [one for one, _ in record.over]]
        names = sorted({cell.type[1][1] for cell in cells if cell.type[0] == "ptr" and is_code(cell.type[1])})
        structs = sorted({name for one in names for name in re.findall(r"struct \w+", self.memory.routines[one])})
        return [f"{one};" for one in structs] + [f"typedef void (*{name})({self.memory.routines[name]});" for name in names] + ([""] if names else [])

    def together(self, record):
        """{the first of the numbers a record has in one place and of one size, one or another by what it is: all of them}: what one
        leaves there the next one finds under its own name, as in the original"""
        if not record.reused:
            return {}
        groups = {}
        for cell in self.named(record) + [one for one, _ in record.over]:
            if cell.type[0] == "int" and not cell.count and not cell.again and not cell.aside:
                groups.setdefault((cell.place, self.memory.size(cell.type), cell.times, cell.more), []).append(cell)
        return {cells[0].name: cells for cells in groups.values() if len(cells) > 1}

    def enums(self):
        out = []
        for name, numbers in self.memory.enums.items():
            out += [f"enum {name}", "{"]
            for index, (one, _, note) in enumerate(numbers):
                line = f"\t{one}{',' if index + 1 < len(numbers) else ''}"
                out.append(f"{line:<33}/* {note} */" if note else line)
            out += ["};", ""]
        return out

    def struct(self, record, head):
        out, together = [head, "{"], self.together(record)
        later = {cell.name for cells in together.values() for cell in cells[1:]}

        def line_of(cell, tabs="\t"):
            line = f"{tabs}{declared(cell)};"
            return f"{line:<{47 - 3 * len(tabs)}}/* {cell.note} */" if cell.note else line

        def say(cell):
            if cell.name in together:
                out.extend(["\tunion", "\t{", *(line_of(one, "\t\t") for one in together[cell.name]), "\t};"])
            elif cell.name not in later:
                out.append(line_of(cell))
        first = [cell.name for cell in self.named(self.memory.records[record.first])] if record.first else []
        said = 0
        for cell in sorted(self.named(record), key=lambda cell: cell.name not in first):
            if cell.again:
                continue
            if first and cell.name not in first and out[-1] != "" and said == len(first):
                out.append("")
            say(cell)
            said += 1
        if record.over and record.base is None:
            out += ["", "\t/* what only some have */"]
            for cell, _ in record.over:
                say(cell)
        return out + ["};", ""]

    @staticmethod
    def named(record):
        """A record's cells, but for the bytes nothing has a name for: the C has no place for those"""
        return [cell for cell in record.cells if not cell.blank]

    def shared_header(self):
        """The records and the variables of the memories the programs share"""
        records = [self.memory.memories[name] for name in sorted(self.shared)]
        out = [*self.memory.head, ""] if self.memory.head else []
        out += self.typedefs(records)
        for name in self.reached(records, overs=False):
            if not self.memory.records[name].extern:
                out += self.struct(self.memory.records[name], f"struct {name}")
        for record in records:
            out += self.struct(record, f"struct {record.name}")
            out += [f"extern struct {record.name} {record.name};", ""]
        return "\n".join(out)

    def header(self, others):
        """The program's own; 'others' are the records the shared header has"""
        memory = self.memory
        out = self.enums() + self.typedefs([memory.data, *(record for name, record in memory.memories.items() if name not in self.shared)])
        own = [record for name, record in memory.memories.items() if name not in self.shared]
        for name in self.reached(own + [memory.data, *(memory.memories[name] for name in self.shared)], sorted(memory.records)):
            if name not in others and name not in WHOLE:
                others = others | {name}
                if not memory.records[name].extern:
                    out += self.struct(memory.records[name], f"struct {name}")
        for record in own:
            out.append(f"#define {record.name} GAME_NAME(GAME_PROGRAM, {record.name})")
            out += self.struct(record, f"struct {record.name}")
            out += [f"extern struct {record.name} {record.name};", ""]
        overs = [(record, cell) for record in memory.memories.values() for cell, _ in record.over]
        if overs:
            out.append("/* what shares its place with something else in the original */")
            out += [f"extern {declared(cell)};" for _, cell in overs] + [""]
        if self.tables:
            out.append("/* the program's data, from the assets (data.c) */")
            for cell in self.tables:
                if cell.name in self.clash:
                    out.append(f"#define {cell.name} GAME_NAME(GAME_PROGRAM, {cell.name})")
                said = f"GAME_DATA {declared(cell)}"
                if cell.type[0] == "ptr":
                    said = declared(cell)     # (a const of the pointers themselves would go with whatever goes over them)
                out.append(f"extern {said};" + (f" /* {cell.note} */" if cell.note else ""))
            out.append("")
        return "\n".join(out)

    # ---- the shapes ----

    def shape(self, name):
        return f"{name}_shape"

    def cell_line(self, cell, owner, at=None):
        kind, record = cell.type, "NULL"
        if kind[0] == "int":
            said = "GAME_LETTER" if is_letter(kind) else "GAME_COLOUR" if is_colour(kind) else "GAME_TRAITS" if is_traits(kind) else f"GAME_{kind[3].upper()}" if is_digits(kind) else "GAME_NUMBER"
            if times := of_times(cell):
                record = f"NULL, {times}"
        elif kind[0] == "struct":
            said, record = "GAME_RECORD", f"&{self.shape(kind[1])}"
        else:
            said = ROUTINES.get(kind[3][0], "GAME_ROUTINE") if is_code(kind[1]) else "GAME_SCRIPT_POINTER" if self.is_made(kind[1]) else KINDS[kind[3][0]]
            if kind[3][1:]:
                record = f"NULL, 0x{kind[3][1:]}"
        size = self.memory.size(kind)
        base = f"((struct {owner} *)0)->{cell.name}" if owner else cell.name
        one = f"sizeof({base}{'[0]' if cell.count else ''})"
        place = at or f"offsetof(struct {owner}, {cell.name})"
        if cell.mask:
            record = f"NULL, 0, NULL, 0, 0, 0x{cell.mask:X}"
        return f"\t{{ 0x{cell.place:X}, {max(cell.count, 1)}, {place}, {one}, {said}, {size}, {record} }},"

    def users(self, folder):
        """{a field of the records' own: the routines, of those a record may be run by, that use it themselves or by a call}"""
        bodies = {}
        for path in sorted(folder.rglob("*.c")):
            for name, body in re.findall(r"^\w[^\n;=]*?\b(\w+)\([^;{}]*\)\n\{\n(.*?)^\}", path.read_text(encoding="utf-8"), re.M | re.S):
                bodies[name] = set(re.findall(r"(?:->|\.)(\w+)", body)), set(re.findall(r"\b(\w+)\(", body)), body
        reached = {}
        for _, routine in self.routines:
            seen, work = set(), [routine]
            while work:
                name = work.pop()
                if name not in seen and name in bodies:
                    seen.add(name)
                    work += bodies[name][1]
            reached[routine] = set().union(*(bodies[name][0] for name in seen)), seen
        # (of a row of numbers, those that reach one of the functions its line names: the others only write it in another record;
        # and of what is kept as how far it is from a place, which says which of several scripts it is of)
        def using(field, named):
            return [routine for _, routine in sorted(self.routines)
                    if named and routine in named or field in reached[routine][0] and (named is None or reached[routine][1] & named)]

        # (what is run as soon as a record is left to it, always, is never waiting)
        given, at_once = set(), set()
        for _, _, body in bodies.values():
            for name, called in re.findall(r"->handler = (\w+);(?:\s*(\w+)\()?", body):
                (at_once if name == called else given).add(name)
        run_at_once = at_once - given

        def starting(field, routines):
            """Those that write it before they read it, themselves or by a call: a record that waits for one of them to run has
            something else there"""
            def first(name, seen):
                for found in re.finditer(rf"->{field}\b(?:\[\w+\])?( = )?|(?<!\w)(\w+)\(", bodies[name][2]):
                    if not found[2]:
                        return "written" if found[1] else "read"
                    if found[2] in bodies and found[2] not in seen and (by_call := first(found[2], seen | {found[2]})):
                        return by_call
                return None
            return [routine for routine in routines if routine in bodies and routine not in run_at_once
                    and first(routine, {routine}) == "written"]

        def followed(field):
            """Those that use it, and the ones they leave the record to"""
            users, known = using(field, None), {routine for _, routine in self.routines}
            left = {name for routine in users if routine in bodies for name in re.findall(r"->handler = (\w+);", bodies[routine][2])}
            # (or a function they call does)
            left |= {name for routine in users for called in reached[routine][1] if called in bodies
                     for name in re.findall(r"\bobject->handler = (\w+);", bodies[called][2])}
            return [routine for _, routine in sorted(self.routines) if routine in users or routine in left & known]
        return lambda field, named, aside=False: (followed(field) if aside else using(field, named), starting(field, using(field, named)))

    def shapes(self, names, users=None):
        """'users', for the tests, says which routines use a field"""
        out = []
        for name in names:
            record, said = self.memory.records[name], WHOLE.get(name, name)
            others = "NULL, 0"
            if record.extern:
                out += [f"static const game_cell {name}_cells[] = {{ {{ 0x0, 1, 0, 0, GAME_PLACE, 1, NULL }} }};",
                        f"static const game_shape {self.shape(name)} = {{ 0x{record.size:X}, sizeof(struct {said}), {name}_cells, 1, NULL, 0 }};", ""]
                continue
            cells = compared(self.named(record))
            if record.over:
                handler = next((cell for cell in record.cells if cell.name == "handler"), None)
                lines = []
                for cell, named in record.over:
                    # (one that is there before the rest is of no routine's)
                    line, runs, starts, told = self.cell_line(cell, said), [], [], (cell.before or bool(cell.aside)) and bool(users)
                    if cell.aside and users and handler:
                        runs, starts = users(cell.name, None, aside=True)
                    # (a record that has something else where the routine is, whole, is run by none)
                    if users and handler and not told and not cell.place <= handler.place < cell.place + self.memory.size(cell.type) * max(cell.count, 1):
                        runs, starts = users(cell.name, named if cell.count > 1 and cell.type[0] in ("int", "struct") or cell.type[0] == "ptr" and len(cell.type[3]) > 1 else None)
                    if runs or told:
                        out += [f"static void (*const {name}_{cell.name}_runs[])(void) =", "{",
                                *(f"\t(void (*)(void)){routine}," for routine in runs), "\tNULL,",
                                *(f"\t(void (*)(void)){routine}," for routine in starts), "\tNULL", "};", ""]
                        line = line.replace(" },", f"{'' if ', 0x' in line.rpartition(' GAME_')[2] else ', 0'}, {name}_{cell.name}_runs, {f'offsetof(struct {said}, handler)' if handler else 0} }},")
                    if cell.aside and users:
                        line = line.replace(" },", f", 0x{cell.aside:X} }},")
                    lines.append(line)
                out += [f"static const game_cell {name}_others[] =", "{"]
                out += lines + ["};"]
                others = f"{name}_others, {len(record.over)}"
            out += [f"static const game_cell {name}_cells[] =", "{"]
            out += [self.cell_line(cell, said) for cell in cells]
            out += ["};", f"static const game_shape {self.shape(name)} = {{ 0x{record.size:X}, sizeof(struct {said}), {name}_cells, "
                    f"{len(cells)}, {others} }};", ""]
        return out

    def by_value(self, cells):
        found = []

        def visit(name):
            for cell in self.memory.records[name].cells + [one for one, _ in self.memory.records[name].over]:
                if inner(cell.type):
                    visit(inner(cell.type))
            if name not in found:
                found.append(name)
        for cell in cells:
            if inner(cell.type):
                visit(inner(cell.type))
        return found

    def definitions(self):
        return [f"{declared(cell)};" for cell in self.tables]

    def tables_by_name(self, variables, either=()):
        """data.c when the assets have the tables by their names (tables.py): the tables and what each is made of. 'variables' are
        those that a table points to, and 'either' the records whose fields that share a place with others are given too"""
        kinds = {"int": "TABLE_NUMBERS", "struct": "TABLE_RECORDS"}
        cells = [cell for cell in self.tables if not cell.blank and cell.name != "-"]
        pointed = [(name, next(cell for cell in self.memory.memories[name.partition(".")[0]].cells if cell.name == name.partition(".")[2]))
                   for name in variables]

        def of(cell):
            return "TABLE_LETTERS" if is_letter(cell.type) else "TABLE_COLOURS" if is_colour(cell.type) else "TABLE_TRAITS" if is_traits(cell.type) else kinds.get(cell.type[0]) or (
                "TABLE_ROUTINES" if is_code(cell.type[1]) else "TABLE_LINKS")

        def fields(kind):
            return f"{kind[1]}_fields" if kind[0] == "struct" else "NULL"

        def line(name, cell, made_of=None):
            return f"\tTABLE_OF{'_MANY' if cell.count else ''}({of(cell)}, {name}, {made_of or fields(cell.type)}),"
        out = self.definitions() + [""]
        for name in sorted({cell.names for record in self.by_value(cells) for cell in self.memory.records[record].cells if cell.names}):
            out += [f"static const char *const {name}_names[] =", "{", *(f'\t"{word}",' for _, word, _ in self.memory.enums[name]), "\tNULL", "};", ""]
        for name in self.by_value(cells):
            said, many = WHOLE.get(name, name), {True: "S", False: ""}
            out += [f"static const struct table_field {name}_fields[] =", "{"]
            others = [cell for cell, _ in self.memory.records[name].over] if name in either else []
            for cell in self.memory.records[name].cells + others:
                if cell.blank or cell.again:
                    continue
                what = "RECORD" if cell.type[0] == "struct" else "LETTER" if is_letter(cell.type) else "COLOUR" if is_colour(cell.type) else "TRAIT" if is_traits(cell.type) else "NUMBER" if cell.type[0] == "int" else "ROUTINE" if is_code(cell.type[1]) else "LINK"
                own = f", {fields(cell.type)}" if what == "RECORD" else ""
                if cell.names:
                    what, own = "NAMED", f", {cell.names}_names"
                out.append(f"\t{what}{many[bool(cell.count)]}({said}, {cell.name}{own}),")
            out += ["\tEND_OF_FIELDS", "};", ""]
        out += ["static const struct table tables[] =", "{", *(line(cell.name, cell) for cell in cells), "};", ""]
        if pointed:
            out += ["/* the variables that some of them point to (to one of their elements, whole) */", "static const struct table variables[] =", "{",
                    *(line(name, cell, "NULL") for name, cell in pointed), "};", ""]
        used = {cell.type[1] for record in self.by_value(cells) for cell in self.memory.records[record].cells if cell.type[0] == "ptr"}
        used |= {cell.type[1] for cell in cells if cell.type[0] == "ptr"}
        routines = [name for _, name in sorted(self.routines)] if any(is_code(kind) for kind in used) else []
        if routines:
            out += ["static const struct table_routine routines[] =", "{", *(f"\tTABLE_ROUTINE({name})," for name in routines), "};", ""]
        out += ["const struct program_tables game_tables =", "{", "\ttables, sizeof(tables) / sizeof(tables[0]),",
                "\tvariables, sizeof(variables) / sizeof(variables[0])," if pointed else "\tNULL, 0,",
                "\troutines, sizeof(routines) / sizeof(routines[0])" if routines else "\tNULL, 0", "};", ""]
        return "\n".join(out)

    def data(self, pieces):
        """'pieces' are the assets' [(place, length, name)]; None: the tests' own, with where the original has each table"""
        # (the ones of 'made' records are the game's own tests' to pack)
        cells, out = [cell for cell in compared(self.tables) if not self.is_made(cell.type)] + self.outside, []
        if pieces is not None:
            out += self.definitions()
        lengths = {(cell.type[1], length, self.memory.rest(cell)) for cell in cells if (length := self.memory.length(cell)) is not None}
        out += [""] + self.shapes(self.by_value(cells))
        cuts = {(cell.type[1], left) for cell in cells if (left := self.memory.cut(cell)) is not None}
        cuts |= {(self.memory.records[name].cells[-1].type[1], left) for name, _, left in lengths if left}
        for name, left in sorted(cuts):
            # (the last of a list, which only says that it is)
            fit = [cell for cell in self.memory.records[name].cells if cell.place + self.memory.size(cell.type) * max(cell.count, 1) <= left]
            out += [f"static const game_cell {name}_last_{left}_cells[] =", "{", *(self.cell_line(cell, name) for cell in fit),
                    "};", f"static const game_shape {name}_last_{left}_shape = {{ 0x{left:X}, sizeof(struct {name}), "
                    f"{name}_last_{left}_cells, {len(fit)}, NULL, 0 }};", ""]
        for name, length, left in sorted(lengths):
            # (one that ends before all it can have)
            record = self.memory.records[name]
            fields = self.named(record)
            last = fields[-1]
            told, size = name, last.place + length * self.memory.size(last.type)
            name = f"{name}_{length}{'_cut' if left else ''}"
            out += [f"static const game_cell {name}_cells[] =", "{"]
            out += [self.cell_line(cell, WHOLE.get(told, told)) for cell in fields[:-1]]
            out += [self.cell_line(last, WHOLE.get(told, told)).replace(f"0x{last.place:X}, {last.count}, ", f"0x{last.place:X}, {length}, ", 1)]
            if left:
                one = f"{last.name}[{length}]"
                out += [f"\t{{ 0x{size:X}, 1, offsetof(struct {told}, {one}), sizeof(((struct {told} *)0)->{one}), GAME_RECORD, {left}, "
                        f"&{last.type[1]}_last_{left}_shape }},"]
            out += ["};", f"static const game_shape {name}_shape = {{ 0x{size + left:X}, "
                    f"sizeof(struct {WHOLE.get(told, told)}), {name}_cells, {len(fields) + bool(left)}, NULL, 0 }};", ""]
        out += ["/* each table: " + ("the piece of the assets it begins in, and how far into it" if pieces is not None else "where the original has it") + " */",
                "const game_piece game_pieces[] =", "{"]
        for cell in cells:
            place, name = (0, "") if pieces is None else max(
                ((start, name) for start, length, name in pieces if start <= cell.place < start + length), default=(None, None))
            said_piece = "NULL" if pieces is None else f'"{name}"'
            if name is None:
                raise SystemExit(f"{cell.name}: no piece of the assets has {cell.place:06X}")
            kind = cell.type
            length = self.memory.length(cell)
            rest = self.memory.rest(cell)
            record = f"&{self.shape(kind[1] if length is None else f'{kind[1]}_{length}' + ('_cut' if rest else ''))}" if kind[0] == "struct" else "NULL"
            said = "GAME_LETTER" if is_letter(kind) else "GAME_COLOUR" if is_colour(kind) else "GAME_TRAITS" if is_traits(kind) else f"GAME_{kind[3].upper()}" if is_digits(kind) else "GAME_NUMBER" if kind[0] == "int" else "GAME_RECORD" if record != "NULL" else ROUTINES.get(kind[3][0], "GAME_ROUTINE") if is_code(kind[1]) else "GAME_SCRIPT_POINTER" if self.is_made(kind[1]) else KINDS[kind[3][0]]
            left = self.memory.cut(cell)
            if left is not None:
                last = cell.count - 1
                out.append(f"\t{{ (void *)&{cell.name}[{last}], {said_piece}, 0x{cell.place - place + last * self.memory.size(kind):X}, 1, "
                           f"sizeof({cell.name}[0]), GAME_RECORD, {left}, &{self.shape(f'{kind[1]}_last_{left}')} }},")
                if not last:
                    continue
                cell = replace(cell, count=last)
            if said == "GAME_SCRIPT_POINTER" and kind[3] in ("~", "-"):
                # (from itself, or from its table's first)
                for index in range(max(cell.count, 1)):
                    out.append(f"\t{{ (void *)&{cell.name}[{index}], {said_piece}, 0x{cell.place - place + 2 * index:X}, 1, sizeof({cell.name}[0]), "
                               f"{said}, 2, NULL, 0x{cell.place + (2 * index if kind[3] == '~' else 0):X} }},")
                continue
            # (where what it counts from is not itself)
            base = f", 0x{kind[3][1:]}" if kind[0] == "ptr" and not is_code(kind[1]) and kind[3][1:] else ""
            base = f", {of_times(cell)}" if of_times(cell) else base
            base += f"{'' if base else ', 0'}, {cell.past}" if cell.past else ""
            out.append(f"\t{{ (void *){'' if cell.count else '&'}{cell.name}, {said_piece}, 0x{cell.place - place:X}, {max(cell.count, 1) + cell.past}, "
                       f"sizeof({cell.name}{'[0]' if cell.count else ''}), {said}, "
                       f"{self.memory.size(kind) if length is None else self.records_size(kind, length) + rest}, {record}{base} }},")
        return "\n".join(out + ["};", f"const size_t game_piece_count = {sum(line.startswith(chr(9) + '{ (void *)') for line in out)};", ""])

    def records_size(self, kind, length):
        last = self.memory.records[kind[1]].cells[-1]
        return last.place + length * self.memory.size(last.type)

    def state(self, folder):
        """The tests' own; 'folder' has the program's C"""
        memories = [record for name, record in self.memory.memories.items()]
        cells = [cell for record in memories for cell in record.cells + [one for one, _ in record.over]]
        out = self.shapes(self.by_value(cells), self.users(folder))
        images = []
        for record in memories:
            out += [f"static const game_cell {record.name}_cells[] =", "{"]
            out += [self.cell_line(cell, record.name) for cell in self.named(record)]
            out += ["};", f"static const game_shape {record.name}_shape = {{ 0x{record.size:X}, sizeof(struct {record.name}), "
                    f"{record.name}_cells, {len(compared(self.named(record)))}, NULL, 0 }};", ""]
            if record.copied:
                out += [f"static const game_copied {record.name}_copied[] =", "{"]
                out += [f"\t{{ 0x{place:X}, 0x{size:X}, 0x{count:X}, 0x{start:X} }}," for place, size, count, start in record.copied] + ["};", ""]
            images.append(f"\t{{ &{record.name}, 0x{record.base:06X}, &{record.name}_shape{f', {record.name}_copied, {len(record.copied)}' if record.copied else ''} }},")
        for record in memories:
            for cell in record.tests:
                out[:0] = [f"static {declared(cell)};", ""]
            for cell, _ in [one for one in record.over if not one[0].aside] + [(one, None) for one in record.tests]:
                name = f"{cell.name}_alone"
                size = self.memory.size(cell.type) * max(cell.count, 1)
                line = self.cell_line(cell, None, "0").replace(f"0x{cell.place:X}, ", "0x0, ", 1)
                out += [f"static const game_cell {name}_cells[] =", "{", line, "};",
                        f"static const game_shape {name}_shape = {{ 0x{size:X}, sizeof({cell.name}), {name}_cells, 1, NULL, 0 }};", ""]
                line = f"\t{{ {'' if cell.count else '&'}{cell.name}, 0x{record.base + cell.place:06X}, &{name}_shape{', NULL, 0, true' if cell.before else ''} }},"
                images.insert(0 if cell.before or cell in record.tests else len(images), line)
        out += ["const game_routine game_routines[] =", "{", *(f"\t{{ 0x{address:06X}, (void (*)(void)){name} }}," for address, name in
                sorted(self.routines)), "\t{ 0, NULL },", "};", f"const size_t game_routine_count = {len(self.routines)};", ""]
        return "\n".join(out + ["const game_image game_images[] =", "{", *images, "};", f"const size_t game_image_count = {len(images)};", ""])

    def variables(self):
        """The definitions of the program's variables"""
        out = [f"struct {name} {name};" for name in self.memory.memories if name not in self.shared]
        return "\n".join(out + [f"{declared(cell)};" for record in self.memory.memories.values() for cell, _ in record.over])


def pieces_of(layout):
    found = []
    for line in layout.read_text(encoding="utf-8").splitlines():
        match = re.match(r"(\w+) ([0-9A-Fa-f]+) (\d+) ", line)
        if match:
            found.append((int(match[2], 16), int(match[3]), match[1]))
    return found
