"""
Name:        program.py
Description: a decompiled program as the passes see it: its functions, their statements with exact values in them, and the C
             they are written back as
Version:     0.1.0
Created:     24-12-2026
Modified:    24-12-2026
Author:      Sebastian Toyos

The statements are tree.py's, with values (value.py) where the C had expressions: a Set has the leaf it writes and the whole
value it gets, so that "x += y" is x = x + y here, and a part written alone is the whole with the rest kept.
"""
from . import tree, value as v
from .symbols import Symbols

COMPOUND = {"+=": "+", "-=": "-", "*=": "*", "&=": "&", "|=": "|", "^=": "^", "<<=": "<<", ">>=": ">>", "/=": "/", "%=": "%"}
BLOCKS = (tree.If, tree.While, tree.DoWhile, tree.Forever, tree.For, tree.Switch, tree.Block)


def inner_blocks(statement):
    """The lists of statements in one"""
    kind = type(statement)
    if kind is tree.If:
        return [statement.yes] + ([statement.no] if statement.no is not None else [])
    if kind is tree.Switch:
        return [body for _, body in statement.cases]
    if kind in BLOCKS:
        return [statement.body]
    return []


def statements(body):
    """Every statement of a body, the inner ones too"""
    for statement in body:
        yield statement
        if type(statement) is tree.For:
            yield statement.start
            yield statement.step
        for block in inner_blocks(statement):
            yield from statements(block)


SLOTS = {tree.Set: ("value",), tree.Do: ("value",), tree.If: ("test",), tree.While: ("test",), tree.DoWhile: ("test",),
         tree.For: ("test",), tree.Switch: ("value",), tree.Return: ("value",)}


def values(statement):
    """The values a statement itself works out: what it assigns and the ones in the place it writes, a test"""
    found = [getattr(statement, slot) for slot in SLOTS.get(type(statement), ()) if getattr(statement, slot) is not None]
    if type(statement) is tree.Set:
        found += list(statement.place[4])
    return found


def change_values(statement, change):
    """Puts change(value) in the place of each value of a statement"""
    for slot in SLOTS.get(type(statement), ()):
        if getattr(statement, slot) is not None:
            setattr(statement, slot, change(getattr(statement, slot)))
    if type(statement) is tree.Set and statement.place[4]:
        statement.place = v.with_kids(statement.place, [change(kid) for kid in statement.place[4]])


class Function:
    """One of the program's: 'locals' has what each variable is (bits, signed), its parameters' too; for a parameter that is
    a pointer to a result, "*name" has what it points to"""

    def __init__(self, source, program):
        self.source, self.program = source, program
        self.name, self.comment, self.type = source.name, source.comment, source.type
        self.params = [(kind, name) for kind, name in source.params]
        self.locals = {}
        for kind, name in self.params:
            self.locals[("*" if kind.stars else "") + name] = v.WIDTHS[kind.name]
            if kind.stars:
                self.locals[name] = (32, False)
        self.body = None

    def lift(self):
        for statement in tree_statements(self.source.body):
            if isinstance(statement, tree.Declare):
                for _, name, _ in statement.names:
                    self.locals[name] = v.WIDTHS[statement.type]
        self.reader = v.Lifter(self.program.symbols, self.program.signatures, self.locals)
        self.body = self.lift_body(self.source.body)

    def lift_body(self, body):
        out = []
        for statement in body:
            kind = type(statement)
            if kind is tree.Declare:
                for _, name, value in statement.names:
                    # (every variable starts at 0 in the decompiler's C: said again where it is read before it is set)
                    if value is not None and value != tree.Num(0, "0"):
                        out.append(self.assign(tree.Name(name), value))
                continue
            made = self.lift_one(statement)
            if made is not None:
                out.append(made)
        return out

    def assign(self, place, value):
        leaf, low, bits = self.reader.place(place)
        value = v.trunc(value if isinstance(value, tuple) else self.reader.read(value)[0], bits)
        if bits != leaf[1]:
            kept = v.make("and", leaf, v.number(~(v.full(bits) << low), leaf[1]))
            value = v.make("or", kept, v.shift("shl", v.zext(value, leaf[1]), low))
        return tree.Set("=", leaf, value)

    def lift_one(self, statement):
        kind = type(statement)
        if kind is tree.Set:
            if statement.op == "=":
                return self.assign(statement.place, statement.value)
            return self.assign(statement.place, tree.Binary(COMPOUND[statement.op], statement.place, statement.value))
        if kind is tree.Do:
            if isinstance(statement.value, tree.Step):
                op = "+" if statement.value.op == "++" else "-"
                return self.assign(statement.value.value, tree.Binary(op, statement.value.value, tree.Num(1, "1u")))
            if isinstance(statement.value, tree.Cast) and statement.value.type.name == "void":
                return None                     # (a read of which nothing comes)
            value = self.reader.read(statement.value)[0]
            while value[0] in ("zext", "sext"):
                value = value[2]
            return tree.Do(value)
        if kind is tree.If:
            return tree.If(self.reader.test(statement.test), self.lift_body(statement.yes),
                           None if statement.no is None else self.lift_body(statement.no))
        if kind is tree.While:
            return tree.While(self.reader.test(statement.test), self.lift_body(statement.body))
        if kind is tree.DoWhile:
            return tree.DoWhile(self.lift_body(statement.body), self.reader.test(statement.test))
        if kind is tree.Forever:
            return tree.Forever(self.lift_body(statement.body))
        if kind is tree.For:
            return tree.For(self.lift_one(statement.start), self.reader.test(statement.test), self.lift_one(statement.step),
                            self.lift_body(statement.body))
        if kind is tree.Switch:
            value = self.reader.read(statement.value)[0]
            return tree.Switch(value, [([None if case is None else self.reader.read(case)[0] for case in cases], self.lift_body(body))
                                       for cases, body in statement.cases])
        if kind is tree.Return:
            if statement.value is None:
                return tree.Return(None)
            return tree.Return(v.trunc(self.reader.read(statement.value)[0], v.WIDTHS[self.type.name][0]))
        if kind is tree.Block:
            return tree.Block(self.lift_body(statement.body))
        return statement

    # ---- back to C ----

    def write(self):
        """The function as tree.py's, to print"""
        typed = self.program.typed
        if typed is None:
            self.writer = v.Writer(self.program.signatures, self.program.symbols)
            return tree.Function(self.comment, self.type, self.name, self.params, self.declarations() + self.write_body(self.body))
        self.writer = typed.writer(self)
        params = [(typed.param(self, kind, name), name) for kind, name in self.params]
        return tree.Function(self.comment, typed.result(self), self.name, params, self.declarations() + self.write_body(self.body))

    def declarations(self):
        used = set()
        for statement in statements(self.body):
            for value in values(statement) + ([statement.place] if type(statement) is tree.Set else []):
                for part in v.walk(value):
                    if part[0] == "leaf" and part[3][0] in ("local", "ref"):
                        used.add(part[3][1])
        params = {name for _, name in self.params}
        unset = self.unset()
        groups, pointers = {}, {}
        for name, (bits, signed) in self.locals.items():
            if name in used and name not in params:
                record = self.program.typed and self.program.typed.local(self, name)
                if record:
                    pointers.setdefault(record, []).append(name)
                else:
                    groups.setdefault(("" if signed else "u") + f"int{bits}_t", []).append(name)
        return [tree.Declare(kind, [(0, name, tree.Num(0, "0") if name in unset else None) for name in sorted(names)])
                for kind, names in sorted(groups.items(), key=lambda pair: pair[0].lstrip("u"))] + \
               [tree.Declare(kind.rstrip(" *"), [(self.program.typed.stars(kind), name, tree.Num(0, "NULL") if name in unset else None)
                                    for name in sorted(names)])
                for kind, names in sorted(pointers.items())]

    def unset(self):
        """The variables that may be read before they are set, which start at 0"""
        from .flow import Flow
        return Flow(self).read_unset()

    def write_body(self, body):
        return [self.write_one(statement) for statement in body]

    def test(self, value):
        return self.writer.write(value, "z").c

    def set_text(self, statement):
        leaf, value = statement.place, statement.value
        place = self.writer.place_text(leaf)
        if self.program.typed:
            record = self.writer.kind_of(leaf)
            if record:
                return self.writer.set_pointer(place, value, record)
        bits, signed = leaf[1], leaf[2]
        if value[0] in ("add", "sub", "mul", "and", "or", "xor", "shl", "shr", "sar") and value[2] == leaf:
            kind = value[0]
            if kind in ("shl", "shr", "sar"):
                if kind == "shl" or (kind == "sar") == signed:
                    return tree.Set("<<=" if kind == "shl" else ">>=", place, v.decimal(value[3]))
            else:
                other = value[3]
                if kind in ("add", "sub") and other[0] == "c" and other[2] >> (bits - 1):
                    kind, other = "sub" if kind == "add" else "add", v.number(-other[2], bits)
                if kind in ("add", "sub") and other == ("c", bits, 1):
                    return tree.Do(tree.Step("++" if kind == "add" else "--", place))
                op = {"add": "+=", "sub": "-=", "mul": "*=", "and": "&=", "or": "|=", "xor": "^="}[kind]
                said = self.writer.write((kind, bits, leaf, other), "m").c
                if isinstance(said, tree.Binary) and said.op == op[0]:
                    return tree.Set(op, place, said.right)
        return tree.Set("=", place, self.writer.write(value, "s" if signed and value[0] == "c" else "m").c)

    def write_one(self, statement):
        kind = type(statement)
        if kind is tree.Set:
            return self.set_text(statement)
        if kind is tree.Do:
            said = self.writer.done(statement.value)
            while type(said) is tree.Call and said.name in ("ADDRESS", "LINK") and type(said.args[0]) is tree.Call:
                said = said.args[0]
            return tree.Do(said)
        if kind is tree.If:
            return tree.If(self.test(statement.test), self.write_body(statement.yes),
                           None if statement.no is None else self.write_body(statement.no))
        if kind is tree.While:
            return tree.While(self.test(statement.test), self.write_body(statement.body))
        if kind is tree.DoWhile:
            return tree.DoWhile(self.write_body(statement.body), self.test(statement.test))
        if kind is tree.Forever:
            return tree.Forever(self.write_body(statement.body))
        if kind is tree.For:
            return tree.For(self.set_text(statement.start), self.test(statement.test), self.set_text(statement.step),
                            self.write_body(statement.body))
        if kind is tree.Switch:
            said = self.writer.write(statement.value, "x")
            return tree.Switch(said.c, [([None if case is None else self.writer.write(case, "m").c for case in cases],
                                         self.write_body(body)) for cases, body in statement.cases])
        if kind is tree.Return:
            if statement.value is None:
                return tree.Return(None)
            if self.program.typed and (self.name, "return") in self.program.typed.types:
                return tree.Return(self.writer.pointer(statement.value, self.program.typed.types[self.name, "return"]))
            signed = v.WIDTHS[self.type.name][1]
            return tree.Return(self.writer.write(statement.value, "s" if signed and statement.value[0] == "c" else "m").c)
        if kind is tree.Block:
            return tree.Block(self.write_body(statement.body))
        return statement


def tree_statements(body):
    for statement in body:
        yield statement
        for block in inner_blocks(statement):
            yield from tree_statements(block)


class Program:
    """A program's folder of C, as the decompiler wrote it"""
    typed = None                        # its pointers (pointers.Typed), when the C is to have them
    argument_bits = {}                  # a function of the runtime -> the bits of what it is handed that it looks at

    def __init__(self, folder):
        self.folder = folder
        self.symbols = Symbols(folder / "ram.h", folder / "game.h")
        self.sources = [tree.Source(path) for path in sorted(folder.rglob("*.c")) if path.name != "table.c"]
        self.functions = {}
        self._signatures = None
        for source in self.sources:
            for function in source.functions:
                self.functions[function.name] = Function(function, self)
        for function in self.functions.values():
            function.lift()

        self.no_return = {"stop_at_breakpoint", "invalid_jump", "lost_stack", "start_over"}
        self._reads_first = {}
        # what the runtime calls: nobody here says what it is given
        self.entries = set()

    def reads_first(self, function):
        """The parameters of 'function' that point to what it reads before it writes it"""
        if function.name not in self._reads_first:
            self._reads_first[function.name] = {name for kind, name in function.params if kind.stars}     # (in a circle)
            from .flow import Flow
            flow = Flow(function)
            pointers = {"*" + name for kind, name in function.params if kind.stars}
            self._reads_first[function.name] = {name[1:] for name in flow.live_at_start() & pointers}
        return self._reads_first[function.name]

    def keeps(self, function):
        """The parameters of 'function' that point to what it may leave as it was"""
        key = function.name, "keeps"
        if key not in self._reads_first:
            pointers = {name for kind, name in function.params if kind.stars}
            self._reads_first[key] = pointers                       # (in a circle)
            if pointers:
                from .flow import Flow
                self._reads_first[key] = {name[1:] for name in Flow(function).reach_the_end({"*" + name for name in pointers})}
        return self._reads_first[key]

    @property
    def signatures(self):
        if self._signatures is None or len(self._signatures) != len(self.functions):
            self.sign()
        return self._signatures

    def sign(self):
        """What each function takes and gives, after a change"""
        self._signatures = {name: (function.type, function.params) for name, function in self.functions.items()}

    def write(self, folder):
        for source in self.sources:
            source.functions = [self.functions[function.name].write() for function in source.functions
                                if function.name in self.functions]
            path = folder / source.path.relative_to(self.folder)
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(source.text(), encoding="utf-8", newline="\n")
