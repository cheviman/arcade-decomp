"""
Name:        object_types.py
Description: memory.OBJECT_TYPES: the variables the C keeps as numbers that only ever hold an object, typed
             struct object *: locals, parameters, results handed back through a pointer and values returned
Version:     0.1.0
Created:     22-12-2026
Modified:    22-12-2026
Author:      Sebastian Toyos

The game passes objects in registers, and the decompiler types only the ones it sees read as a structure. Here
every uint32_t of a function is a candidate (its locals and parameters, *p_x of a result, its return value),
and stays one only while everything written to it is an object (address_of() of a typed one, a link between
objects, a slot of the free stack, 0, another candidate) and everything read of it is what an address of an
object allows (read as the record, compared for equality, its halfword stored as a link, its value stored). A
value stepped or worked with is a number, and takes with it whatever it is copied to or passed with: a result's
in and out value and every caller's variable are one. The greatest such set is kept, but only the parts of it
something reads as an object.

The text of the functions is rewritten; it runs before object_links, which names the links of what it types.
"""
import re

OBJECT = "struct object *"
OUT = "struct object **"
GLOBALS = {"current_object", "object_cursor"}
# the 32-bit fields of struct game that hold an object's address
FIELDS = r"game->(?:spawn_first|spawn_last|first_object_address|last_object_address|first_object_link)"
# the halfword links a record holds (object_links.py names them)
LINK_FIELD = r"(?:OBJECT\((?:\*?\w+)\)|\*?\w+)->(?:[\w\.]*(?:child|parent|object|link|list|head|boulder|leader)[\w]*)"
HEAD = re.compile(r"^(static )?([\w][\w \*]*?)\b(\w+)\((.*)\)$")
DECLARATION = re.compile(r"^(\t+)(struct \w+ \*+|u?int\d+_t |bool )(.*);$")
ZERO = ("0", "0u")
# a use of a variable of these names: not a field, and not the tag of a structure of the same name
VARIABLE = r"(?<![\w.>])(?<!struct )(?:%s)\b"
KEYWORDS = frozenset("auto bool break case char const continue default do double else enum extern false float for goto "
                     "if inline int long register restrict return short signed sizeof static struct switch true typedef "
                     "union unsigned void volatile while".split())
# a variable named after the register it was
REGISTER = re.compile(r"r\d+(?:_\d+)?")
# what a call only hands back, before the call (emit.call_text, memory.OBJECT_LEFTOVERS): no use of either variable
HANDED = re.compile(r"^(\t+)(\*?\w+) = handed\((\*?\w+)\);$")


def split(text):
    out, depth, current = [], 0, ""
    for character in text:
        depth += character in "([{"
        depth -= character in ")]}"
        if character == "," and not depth:
            out.append(current.strip())
            current = ""
        else:
            current += character
    return out + [current.strip()] if current.strip() else out


def closing(text, start):
    depth = 0
    for index in range(start, len(text)):
        depth += text[index] == "("
        depth -= text[index] == ")"
        if not depth:
            return index
    return -1


class Function:
    def __init__(self, lines, start):
        match = HEAD.match(lines[start])
        self.name = match.group(3)
        self.returns = match.group(2).strip()
        self.head = lines[start]
        self.lines = lines
        self.params = []
        for parameter in split(match.group(4)):
            if parameter != "void":
                found = re.match(r"(.*?)(\w+)$", parameter)
                self.params.append((found.group(1).strip(), found.group(2)))
        self.locals = {}
        for line in lines[start + 1:]:
            found = DECLARATION.match(line)
            if found:
                for part in split(found.group(3)):
                    name = re.match(r"\**(\w+)", part)
                    if name:
                        self.locals[name.group(1)] = (found.group(2).strip(), part)
        self.types = {name: kind for kind, name in self.params}
        self.types.update({name: kind for name, (kind, _) in self.locals.items()})
        self.start = start


class Program:
    def __init__(self, texts, outside, allocators=(), untyped=(), strict=False, helpers=()):
        self.texts = texts
        self.allocators = frozenset(allocators)
        self.untyped = frozenset(untyped)
        self.functions = {}
        for key, text in texts.items():
            lines = text.split("\n")
            begin = 0
            for index, line in enumerate(lines):
                if line == "}":
                    for start in range(begin, index):
                        if HEAD.match(lines[start]) and lines[start + 1] == "{":
                            function = Function(lines[start:index + 1], 0)
                            function.key, function.span = key, (start, index + 1)
                            self.functions[function.name] = function
                            break
                    begin = index + 1
        # nodes: (function, name) of a uint32_t, of the value behind a uint32_t *, and (function, "<return>")
        self.nodes = {}
        for function in self.functions.values():
            for kind, name in function.params:
                if kind in ("uint32_t", "uint32_t *"):
                    self.nodes[function.name, name] = kind
            for name, (kind, part) in function.locals.items():
                if kind == "uint32_t" and "[" not in part and not part.startswith("*") \
                        and not name.startswith(("ignored", "result_")):
                    self.nodes[function.name, name] = kind
            if function.returns == "uint32_t":
                self.nodes[function.name, "<return>"] = "uint32_t"
        # a function something reaches by its name alone (a table of functions, the runtime) keeps its types
        everything = re.sub(r"/\*.*?\*/|//[^\n]*", " ", "\n".join(texts.values()) + "\n" + outside, flags=re.S)
        self.by_name = set()
        for match in re.finditer(r"(?<![\w.>])&?\b([A-Za-z_]\w*)\s*[,;}\)]", everything):
            name = match.group(1)
            if name in self.functions and name not in self.functions[name].types:
                self.by_name.add(name)
        for key in [key for key in self.nodes if key[0] in self.by_name]:
            function = self.functions[key[0]]
            if key[1] == "<return>" or key[1] in {param for _, param in function.params}:
                del self.nodes[key]
        self.out_only = self.find_out_only()
        self.bad = {}       # node -> why it is a number
        self.needs = {}     # node -> the nodes that are numbers if it is
        self.joined = {}    # node -> the nodes its value goes to or comes from
        self.evidence = set()    # the nodes a value that is an object is written to (strict), or that are read as one
        self.strict = strict
        self.helpers = frozenset(helpers)    # inline functions of game.h that return struct object *

    def find_out_only(self):
        """The results a function never reads before it writes them: every read of *p is after a write of it, in the
        write's block, and p only goes on to other such results. Whatever the caller had there comes back where the
        function writes nothing, so a caller that keeps a number there can be given the object apart."""
        found = {(function.name, name) for function in self.functions.values()
                 for kind, name in function.params if (function.name, name) in self.nodes and kind == "uint32_t *"}
        while True:
            gone = {key for key in found if not self.writes_first(self.functions[key[0]], key[1], found)}
            if not gone:
                return found
            found -= gone

    def writes_first(self, function, name, found):
        written = []    # the indentations of the writes in force
        for line in function.lines[2:-1]:
            tab = len(line) - len(line.lstrip("\t"))
            if line.strip() == "}":
                written = [depth for depth in written if depth <= tab]
            elif re.match(r"\t*(?:else\b|case\b|default:)", line):    # (another way: the writes of the one before)
                written = [depth for depth in written if depth <= tab]
            if not re.search(r"(?<![\w.>])%s\b" % name, line):
                continue
            write = re.match(r"^\t+\*%s = (.*);$" % name, line)
            if write and not re.search(r"(?<![\w.>])%s\b" % name, write.group(1)):
                written.append(tab)
                continue
            if any(depth <= tab for depth in written):
                continue
            uses = len(re.findall(r"(?<![\w.>])%s\b" % name, line))
            for callee, spans in self.calls(line):
                for index, (start, end) in enumerate(spans):
                    if line[start:end] == name and (callee, self.functions[callee].params[index][1]) in found:
                        uses -= 1
            if uses:
                return False
        return True

    # ---- what an expression is ----

    def node(self, function, expression):
        """The node an expression reads whole, or None."""
        match = re.fullmatch(r"(\*?)(\w+)", expression)
        if not match:
            return None
        key = (function.name, match.group(2))
        kind = self.nodes.get(key)
        if kind is None:
            return None
        return key if (kind == "uint32_t *") == bool(match.group(1)) else None

    def is_object(self, function, expression):
        """True for an expression of type struct object * as the C stands."""
        if re.fullmatch(r"\*?\w+", expression):
            name = expression.lstrip("*")
            if name in GLOBALS and name not in function.types:
                return True
            kind = function.types.get(name)
            return kind == (OUT if expression.startswith("*") else OBJECT)
        match = re.match(r"(?:OBJECT|pointer_to|pointer_if_any)\(", expression)
        if match:
            return closing(expression, match.end() - 1) == len(expression) - 1
        match = re.match(r"(\w+)\(", expression)
        if match and match.group(1) in self.helpers and closing(expression, match.end() - 1) == len(expression) - 1:
            return True
        if match and match.group(1) in self.functions and closing(expression, match.end() - 1) == len(expression) - 1:
            return self.functions[match.group(1)].returns + "" == "struct object *"
        return False

    def need(self, node, other):
        self.needs.setdefault(other, set()).add(node)
        self.join(node, other)

    def join(self, node, other):
        self.joined.setdefault(node, set()).add(other)
        self.joined.setdefault(other, set()).add(node)

    def spoil(self, node, why):
        self.bad.setdefault(node, why)

    def never_written(self, function, value):
        """Whether 'value' is a local that only fills an argument's place: 0 all its life."""
        if not re.fullmatch(r"ignored\w*", value):
            return False
        text = "\n".join(function.lines)
        return not re.search(rf"&{value}\b|\b{value} (?:[-+|&^]|<<|>>)?= (?!0u?[,;])|\b{value}(?:\+\+|--)", text)

    def source(self, function, target, value):
        """What writing 'value' to the node 'target' says of it."""
        value = value.strip()
        if value in ZERO or self.strict and self.never_written(function, value):
            return
        match = re.match(r"address_of\(", value)
        if match and closing(value, match.end() - 1) == len(value) - 1:
            inner = value[match.end():-1]
            if self.is_object(function, inner):
                self.evidence.add(target)
                return
            self.spoil(target, "the address of something else")
            return
        if re.fullmatch(r"0x200000u \| .*(?:mem_read16\(|free_object_stack).*", value):
            self.evidence.add(target)    # (a slot of the free stack)
            return
        match = re.match(r"LINKED\(", value)
        if match and closing(value, match.end() - 1) == len(value) - 1:
            arguments = split(value[match.end():-1])
            if len(arguments) == 2 and re.fullmatch(LINK_FIELD, arguments[1]):
                if self.strict:
                    self.evidence.add(target)
                return
            self.spoil(target, "a place in a page that is no link")
            return
        if re.fullmatch(FIELDS, value):
            if self.strict:
                self.evidence.add(target)
            return
        other = self.node(function, value)
        if other:
            self.need(target, other)
            return
        match = re.match(r"(\w+)\(", value)
        if match and match.group(1) in self.functions and closing(value, match.end() - 1) == len(value) - 1:
            other = (match.group(1), "<return>")
            if other in self.nodes:
                self.need(target, other)
                return
        self.spoil(target, "set to " + re.sub(r"\d+", "N", value)[:50])

    # ---- one statement ----

    def calls(self, text):
        """(callee, its arguments' (start, end) in text) of every call in the text."""
        for match in re.finditer(r"\b(\w+)\(", text):
            if match.group(1) not in self.functions:
                continue
            last = closing(text, match.end() - 1)
            position, found = match.end(), []
            for argument in split(text[match.end():last]):
                position = text.index(argument, position)
                found.append((position, position + len(argument)))
                position += len(argument)
            yield match.group(1), found

    def passed(self, function, callee, index, argument):
        """An argument of a call: what it says of both sides."""
        other = self.functions[callee]
        kind, name = other.params[index]
        parameter = (callee, name)
        if function.name in self.untyped and kind in ("uint32_t", "uint32_t *"):
            self.spoil(parameter, f"passed by {function.name}, left out")
        if kind == "uint32_t *":
            if parameter not in self.nodes:
                node = self.node(function, argument[1:]) if argument.startswith("&") else None
                if node:
                    self.spoil(node, f"written by {callee}'s {name}")
                return
            if argument.startswith("&"):
                inner = argument[1:]
                if re.fullmatch(r"ignored\w*", inner):
                    return
                if inner.startswith("result_"):
                    self.evidence.add(parameter)    # (a typed variable's)
                    return
                node = self.node(function, inner)
            else:
                node = self.node(function, "*" + argument)
            if parameter in self.out_only:
                if node:
                    self.need(node, parameter)    # (a typed variable takes it as it is; a number, apart)
            elif node:
                self.need(node, parameter)
                self.need(parameter, node)
            elif not (argument.startswith("&") and self.is_object(function, argument[1:])):
                self.spoil(parameter, f"a number passed by {function.name}")
        elif kind == "uint32_t":
            if callee in self.allocators:
                return    # (the object it hands back as it was when none is free: no number goes in)
            if parameter in self.nodes:
                node = self.node(function, argument)
                if node:
                    self.join(node, parameter)
                    self.needs.setdefault(node, set()).add(parameter)    # (a number passed makes it one)
                elif argument not in ZERO:
                    self.source(function, parameter, argument)
        elif kind == OBJECT:
            node = self.node(function, argument)
            if node:
                if not self.strict:
                    self.evidence.add(node)

    def scan(self, function):
        for line in function.lines[2:-1]:
            declared = DECLARATION.match(line)
            if declared:
                for part in split(declared.group(3)):
                    match = re.fullmatch(r"(\w+) = (.*)", part)
                    if match and (function.name, match.group(1)) in self.nodes:
                        self.source(function, (function.name, match.group(1)), match.group(2))
                continue
            if HANDED.match(line):
                continue
            statement = line.strip()
            if re.match(r"uint32_t result_\w+ = ", statement) or re.match(r"\w+ = pointer_to\(result_\w+\);", statement):
                continue
            used = []    # spans of the node occurrences the forms below have dealt with
            match = re.fullmatch(r"(\*?\w+) = (.*);", statement)
            offset = line.index(statement) if statement else 0
            if match:
                target = self.node(function, match.group(1))
                if target:
                    self.source(function, target, match.group(2))
                    used.append((offset, offset + len(match.group(1))))
            match = re.fullmatch(r"return (.*);", statement)
            if match and (function.name, "<return>") in self.nodes:
                self.source(function, (function.name, "<return>"), match.group(1))
                node = self.node(function, match.group(1))
                if node:
                    used.append((offset + 7, offset + 7 + len(match.group(1))))
            for callee, spans in self.calls(line):
                for index, (start, end) in enumerate(spans):
                    argument = line[start:end]
                    self.passed(function, callee, index, argument)
                    if self.node(function, argument.lstrip("&")) or self.node(function, "*" + argument):
                        used.append((start, end))
            self.reads(function, line, used)

    def reads(self, function, line, used):
        for match in re.finditer(r"(?<![\w.>])\b([A-Za-z_]\w*)\b", line):
            name = match.group(1)
            key = (function.name, name)
            kind = self.nodes.get(key)
            if kind is None:
                continue
            start, end = match.span()
            if self.strict and line[:start].endswith("struct "):    # (the structure's tag)
                continue
            if kind == "uint32_t *":
                if start and line[start - 1] == "*" and (start == 1 or line[start - 2] in "(\t !~-+*&,"):
                    start -= 1
                else:
                    continue    # (the pointer itself: passed on)
            if any(first <= start < last for first, last in used):
                continue
            before, after = line[:start], line[end:]
            if before.endswith(("OBJECT(", "pointer_to(", "pointer_if_any(")) and after.startswith(")"):
                if not self.strict:
                    self.evidence.add(key)
                continue
            if before.endswith("(uint16_t)") and not re.match(r"\s*(?:[-+*/&|^<>]|\[)", after):
                continue
            if before.endswith("LINKED(") and after.startswith(","):
                continue
            compared = re.match(r" (?:==|!=) ([^&|)?;]+)", after) or re.search(r"([\w\*\->]+) (?:==|!=) $", before)
            if compared:
                other = compared.group(1).strip()
                if other in ZERO:
                    continue
                node = self.node(function, other)
                if node:
                    self.need(key, node)
                    self.need(node, key)
                    continue
                match_address = re.fullmatch(r"address_of\(.*", other)
                if match_address:
                    continue
                self.spoil(key, "compared with a number")
                continue
            # stored, or copied: the whole value goes somewhere
            statement = line.strip()
            word = line[start:end]
            if statement.endswith(f" = {word};") and statement.count(" = ") == 1 \
                    or statement == f"return {word};" \
                    or self.strict and statement.startswith("set_halves32(&") and statement.endswith(f", {word});") \
                    or self.strict and re.match(r"move_(?:halfwords|words|bytes)\w*\(%s, " % word, statement) \
                    or re.match(r"mem_write(?:16|32)\(", statement) and statement.endswith(f", {word});"):
                continue
            self.spoil(key, "worked with: " + re.sub(r"\d+", "N", statement)[:60])

    def report(self, typed):
        """(function, variable, None) of each node typed; (function, variable, why) of each that stays a number
        and is read as an object, why as the chain's source has it."""
        found = [(function, name, None) for function, name in sorted(typed)]
        for function, name in sorted(set(self.nodes) - typed):
            body = "\n".join(self.functions[function].lines)
            uses = len(re.findall(r"(?:OBJECT|pointer_to|pointer_if_any)\(\*?%s\)" % name, body))
            if not uses:
                continue
            node = (function, name)
            for _ in range(100):
                chain = re.match(r"with (\w+)'s (\S+)$", self.bad.get(node, ""))
                if not chain:
                    break
                node = (chain.group(1), chain.group(2))
            found.append((function, name, f"{uses} uses; {node[0]}'s {node[1]}: "
                                          f"{self.bad.get(node, 'no object is ever written to it')}"))
        return found

    def solve(self):
        for function in self.functions.values():
            self.scan(function)
            if function.name in self.untyped:
                for node in [node for node in self.nodes if node[0] == function.name]:
                    self.spoil(node, "left out")
        pending = list(self.bad)
        while pending:
            node = pending.pop()
            for other in self.needs.get(node, ()):
                if other not in self.bad:
                    self.bad[other] = f"with {node[0]}'s {node[1]}"
                    pending.append(other)
        # of what is left, the parts something reads as an object
        typed, seen = set(), set()
        for node in self.nodes:
            if node in self.bad or node in seen:
                continue
            group, work = [], [node]
            seen.add(node)
            while work:
                current = work.pop()
                group.append(current)
                for other in self.joined.get(current, ()):
                    if other not in seen and other not in self.bad and other in self.nodes:
                        seen.add(other)
                        work.append(other)
            if any(each in self.evidence for each in group):
                typed.update(group)
        return typed


class Writer:
    """The functions' text with the nodes of 'typed' as pointers."""

    def __init__(self, program, typed):
        self.program = program
        self.typed = typed
        self.counts = {"locals": 0, "parameters": 0, "results": 0, "returns": 0}
        for function in program.functions.values():
            for kind, name in function.params:
                if (function.name, name) in typed:
                    self.counts["results" if kind == "uint32_t *" else "parameters"] += 1
            self.counts["locals"] += sum((function.name, name) in typed for name in function.locals)
            self.counts["returns"] += (function.name, "<return>") in typed

    def is_typed(self, function, expression):
        """A typed node read whole."""
        node = self.program.node(function, expression)
        return node is not None and node in self.typed

    def returns_object(self, name):
        return (name, "<return>") in self.typed

    def object(self, function, expression):
        """'expression', where the C wants struct object *."""
        if self.program.strict and self.program.never_written(function, expression.strip()):
            return "NULL"
        expression = expression.strip()
        if expression in ZERO or expression == "NULL":
            return "NULL"
        if self.is_typed(function, expression) or re.fullmatch(r"\*?\w+", expression) \
                and self.program.is_object(function, expression):
            return expression
        match = re.match(r"(\w+)\(", expression)
        if match and closing(expression, match.end() - 1) == len(expression) - 1:
            name = match.group(1)
            inner = expression[match.end():-1]
            if name == "address_of":
                return self.object(function, inner)
            if name == "OBJECT" and self.is_typed(function, inner):
                return inner
            if name in ("OBJECT", "pointer_to", "pointer_if_any"):
                return self.number(function, expression)
            if name in self.program.functions and (self.returns_object(name)
                                                   or self.program.functions[name].returns == "struct object *"):
                return self.call(function, expression)
        return f"pointer_to({self.number(function, expression)})"

    def call(self, function, expression):
        """A call of one of the program's functions, its arguments as its parameters now are."""
        match = re.match(r"(\w+)\(", expression)
        name, inner = match.group(1), expression[match.end():-1]
        callee = self.program.functions[name]
        found = []
        for index, argument in enumerate(split(inner)):
            kind, parameter = callee.params[index]
            typed = (name, parameter) in self.typed
            if not typed:
                found.append(self.number(function, argument))
            elif kind == "uint32_t":
                if name in self.program.allocators and not (self.is_typed(function, argument)
                                                            or self.program.is_object(function, argument)
                                                            or argument.startswith("address_of(")):
                    found.append("NULL")
                else:
                    found.append(self.object(function, argument))
            elif re.fullmatch(r"&ignored\w*", argument):
                self.ignored = True
                found.append("&ignored_object")
            else:
                inner = argument[1:] if argument.startswith("&") else "*" + argument
                node = self.program.node(function, inner)
                if (name, parameter) in self.program.out_only and node is not None and node not in self.typed:
                    made = "made_" + re.sub(r"^\*?(?:p_)?", "", inner)
                    self.wraps[made] = inner
                    found.append("&" + made)
                else:
                    found.append(argument)    # (&x of a typed variable, or the p_x passed on)
        return f"{name}({', '.join(found)})"

    def number(self, function, text):
        """'text' with the typed nodes it reads as they must now be written."""
        out, position = [], 0
        pattern = re.compile(r"(?<![\w.>])([A-Za-z_]\w*)\b")
        while True:
            match = pattern.search(text, position)
            if match is None:
                return "".join(out) + text[position:]
            name, start, end = match.group(1), match.start(), match.end()
            if self.program.strict and text[:start].endswith("struct "):
                out.append(text[position:end])
                position = end
                continue
            if text[end:end + 1] == "(" and name in ("OBJECT", "pointer_to", "pointer_if_any"):
                last = closing(text, end)
                inner = text[end + 1:last]
                if self.is_typed(function, inner):
                    out.append(text[position:start] + inner)
                    position = last + 1
                    continue
                call = re.match(r"(\w+)\(", inner)
                if call and call.group(1) in self.program.functions and self.returns_object(call.group(1)) \
                        and closing(inner, call.end() - 1) == len(inner) - 1:
                    out.append(text[position:start] + self.call(function, inner))
                    position = last + 1
                    continue
            if text[end:end + 1] == "(" and name in self.program.functions:
                last = closing(text, end)
                call = self.call(function, text[start:last + 1])
                statement = text.strip() == text[start:last + 1] + ";"
                if self.returns_object(name) and not statement:
                    if re.match(r" (?:==|!=) 0u?\b", text[last + 1:]):
                        rest = re.match(r" (==|!=) 0u?\b", text[last + 1:])
                        out.append(text[position:start] + f"{call} {rest.group(1)} NULL")
                        position = last + 1 + rest.end()
                        continue
                    call = f"address_of({call})"
                out.append(text[position:start] + call)
                position = last + 1
                continue
            kind = self.program.nodes.get((function.name, name))
            if kind == "uint32_t *":
                if start and text[start - 1] == "*" and (start == 1 or text[start - 2] in "(\t !~-+*&,"):
                    start -= 1
                else:
                    kind = None
            word = text[start:end]
            if kind is None or (function.name, name) not in self.typed:
                out.append(text[position:end])
                position = end
                continue
            after = re.match(r" (==|!=) ", text[end:])
            if after:
                other = re.match(r"(0u?\b|address_of\(|\*?\w+)", text[end + after.end():])
                if other and other.group(1) in ZERO:
                    out.append(text[position:start] + f"{word} {after.group(1)} NULL")
                    position = end + after.end() + other.end()
                    continue
                if other and other.group(1) == "address_of(":
                    last = closing(text, end + after.end() + other.end() - 1)
                    inner = text[end + after.end() + other.end():last]
                    out.append(text[position:start] + f"{word} {after.group(1)} {self.object(function, inner)}")
                    position = last + 1
                    continue
                if other and self.is_typed(function, other.group(1)):
                    out.append(text[position:start] + f"{word} {after.group(1)} {other.group(1)}")
                    position = end + after.end() + other.end()
                    continue
            out.append(text[position:start] + f"address_of({word})")
            position = end

    def wrapped(self, line, wraps):
        """A call that hands an object back to a variable the C keeps a number in: the object apart, and its address
        where the call wrote one (it starts at an object of its own that no call writes, so a 0 written is told from
        nothing written, and the number is never converted)."""
        if not line.endswith(";"):
            raise SystemExit(f"OBJECT_TYPES: a result of an object to a number inside a condition: {line.strip()}")
        tab = re.match(r"\t*", line).group(0)
        out = [tab + "{"]
        out.append(f"{tab}\tstruct object unwritten;")
        out += [f"{tab}\tstruct object *{made} = &unwritten;" for made in wraps]
        out.append("\t" + line)
        for made, target in wraps.items():
            out += [f"{tab}\tif ({made} != &unwritten)", f"{tab}\t\t{target} = address_of({made});"]
        return out + [tab + "}"]

    def head(self, function, line):
        if ")(" in line:    # (a name in a macro: BOARD_ORIGINAL(name)(void), nothing to type)
            return line
        match = HEAD.match(line.rstrip(";"))
        static, returns, name = match.group(1) or "", match.group(2), match.group(3)
        if self.returns_object(name):
            returns = "struct object *"
        params = []
        for kind, parameter in function.params:
            if (name, parameter) in self.typed:
                kind = "struct object *" if kind == "uint32_t" else "struct object **"
            params.append(kind + ("" if kind.endswith("*") else " ") + parameter)
        gap = "" if returns.endswith("*") else " "
        return f"{static}{returns.strip()}{'' if returns.strip().endswith('*') else ' '}{name}" \
               f"({', '.join(params) or 'void'})" + (";" if line.endswith(";") else "")

    def unwrap(self, function, lines):
        """The blocks that hand a typed variable back through a number of its own: without it."""
        index = 0
        while index < len(lines):
            match = re.match(r"^(\t+)\{$", lines[index])
            if not match or not re.match(r"^\t+uint32_t result_\w+ = address_of\(\w+\);$", lines[index + 1]):
                index += 1
                continue
            tab = match.group(1)
            end = lines.index(tab + "}", index)
            block = lines[index + 1:end]
            # the number of a call's own (result_x, x with a suffix where the name is taken) and the variable it is of
            holds = dict(found.groups() for found in
                         (re.match(r"^\t+uint32_t result_(\w+) = address_of\((\w+)\);$", line) for line in block)
                         if found)
            names = list(holds)
            call = block[len(names)]
            left, other = [], set()    # other: left, though the callee now hands back an object
            for name in names:
                target = None
                for callee, spans in self.program.calls(call):
                    for position, (start, stop) in enumerate(spans):
                        if call[start:stop] == f"&result_{name}":
                            target = (callee, self.program.functions[callee].params[position][1])
                if target in self.typed and (self.is_typed(function, holds[name]) or self.program.is_object(function, holds[name])):
                    call = call.replace(f"&result_{name}", f"&{holds[name]}")
                else:
                    left.append(name)
                    if target in self.typed:
                        other.add(name)
            body = []
            for line in block:
                temporary = re.match(r"^\t+uint32_t result_(\w+) = ", line)
                if temporary and temporary.group(1) not in left:
                    continue
                back = re.match(r"^(\t+)(\*?\w+) = pointer_(?:to|if_any)\(result_(\w+)\);$", line)
                if back and back.group(3) not in left:
                    if back.group(2) != holds[back.group(3)]:
                        body.append(f"{back.group(1)}{back.group(2)} = {holds[back.group(3)]};")
                    continue
                if temporary and temporary.group(1) in other:
                    line = f"{line[:line.index('u')]}struct object *result_{temporary.group(1)} = (void *){holds[temporary.group(1)]};"
                if back and back.group(3) in other:
                    line = f"{back.group(1)}{back.group(2)} = (void *)result_{back.group(3)};"
                body.append(line)
            body[body.index(block[len(names)])] = call
            if left:
                lines[index:end + 1] = [lines[index], *body, lines[end]]
            else:
                lines[index:end + 1] = [line[1:] for line in body]
            index += 1
        return lines

    def function(self, function):
        lines = self.unwrap(function, list(function.lines))
        self.ignored = False
        out, objects = [self.head(function, lines[0]), lines[1]], []
        object_line = None
        for line in lines[2:-1]:
            if HANDED.match(line):
                out.append(line)
                continue
            declared = DECLARATION.match(line)
            if declared:
                tab, kind, rest = declared.group(1), declared.group(2), declared.group(3)
                kept = []
                for part in split(rest):
                    match = re.fullmatch(r"(\**\w+(?:\[[^\]]*\])?)(?: = (.*))?", part, re.S)
                    if not match:
                        kept.append(part)
                        continue
                    name, value = match.group(1), match.group(2)
                    if kind == "uint32_t " and (function.name, name) in self.typed:
                        objects.append("*" + name + ("" if value is None else " = " + self.object(function, value)))
                        continue
                    if value is not None:
                        value = self.object(function, value) if kind == OBJECT and name.count("*") == 1 \
                            else self.number(function, value)
                    kept.append(name if value is None else f"{name} = {value}")
                if kind == OBJECT and object_line is None and tab == "\t":    # (no block's own declaration)
                    object_line = len(out)
                if kept:
                    out.append(f"{tab}{kind}{'' if kind.endswith('*') else ''}{', '.join(kept)};")
                elif kind == OBJECT:
                    object_line = None
                continue
            match = re.match(r"^(\t+)(\*?\w+) = (.*);$", line)
            if match:
                tab, target, value = match.groups()
                if self.is_typed(function, target):
                    out.append(f"{tab}{target} = {self.object(function, value)};")
                    continue
                if self.program.is_object(function, target) and (self.is_typed(function, value)):
                    out.append(line)
                    continue
                out.append(f"{tab}{target} = {self.number(function, value)};")
                continue
            match = re.match(r"^(\t+)return (.*);$", line)
            if match and self.returns_object(function.name):
                out.append(f"{match.group(1)}return {self.object(function, match.group(2))};")
                continue
            self.wraps = {}
            written = self.number(function, line)
            if self.wraps:
                out += self.wrapped(written, self.wraps)
                continue
            out.append(written)
        if self.ignored:
            objects.append("*ignored_object = NULL")
        if objects:
            if object_line is not None:
                out[object_line] = out[object_line][:-1] + ", " + ", ".join(objects) + ";"
            else:
                first = 2
                out.insert(first, f"\tstruct object *{', '.join(objects)[1:]};")
                if not any(DECLARATION.match(line) for line in out[first + 1:first + 2]):
                    out.insert(first + 1, "")
        return out + [lines[-1]]


def declarators(declared):
    """A declaration's type without stars and its declarators with their own (DECLARATION's type takes the first's)."""
    base = declared.group(2).rstrip("* ")
    parts = split(declared.group(3))
    parts[0] = declared.group(2)[len(base):].strip() + parts[0]
    return base, parts


def family(siblings, name):
    while name in siblings:
        name = siblings[name]
    return name


def merge(lines, siblings, dropped, parameters, reserved, apart=frozenset()):
    """The variables variables.WEBS_APART kept apart put back together where their types are the same: the webs of
    one register that shared a name, and what a call hands back with what went into it (variables.LEFTOVERS). Where
    a call takes an object and what it hands back is used as a number, the number gets the object's address first;
    where it takes a number and an object is read after, the two stay apart."""
    types = {}
    for line in lines[2:]:
        declared = DECLARATION.match(line)
        if declared:
            base, parts = declarators(declared)
            for part in parts:
                match = re.match(r"(\**)(\w+)", part)
                types[match.group(2)] = base.replace(" ", "") + match.group(1)
    head = HEAD.match(lines[0])
    params = set()
    for parameter in split(head.group(4)):
        found = re.match(r"(.*?)(\w+)$", parameter)
        if found:
            types[found.group(2)] = found.group(1).replace(" ", "")
            params.add(found.group(2))
    parent = {}

    def find(name):
        while parent.get(name, name) != name:
            name = parent[name]
        return name

    def members(name):
        return {other for other in types if find(other) == find(name)}

    def join(first, second):
        if first in apart or second in apart:    # (a later pass types them on their own)
            return
        if first not in types or second not in types or types[first] != types[second] or find(first) == find(second):
            return
        if types[first].startswith("structobject**") or first.startswith("ignored") or second.startswith("ignored"):
            return
        one, two = members(first), members(second)
        if len((one | two) & params) > 1:
            return
        # (a call that writes both must not get one variable twice)
        for line in lines:
            if any(re.search(r"&%s\b(?![\[\.]|->)" % name, line) for name in one) \
                    and any(re.search(r"&%s\b(?![\[\.]|->)" % name, line) for name in two):
                return
        parent[find(first)] = find(second)

    bases = {}
    for name in types:
        bases.setdefault((family(siblings, name), types[name]), []).append(name)
    for group in bases.values():
        for name in group[1:]:
            join(name, group[0])
    for match in map(HANDED.match, lines):
        if match:
            join(match.group(2), match.group(3))
    groups = {}
    for name in types:
        groups.setdefault(find(name), []).append(name)
    renamed = {}
    for group in groups.values():
        # the parameter's name, else one with no number
        best = min(group, key=lambda name: (name not in params, family(siblings, name) != name,
                                            bool(re.search(r"_\d+$", name)), len(name), name))
        renamed.update({name: best for name in group if name != best})
    if renamed:
        pattern = re.compile(VARIABLE % "|".join(map(re.escape, renamed)))
        out = []
        for index, line in enumerate(lines):
            declared = DECLARATION.match(line) if index > 1 else None
            if declared:
                base, parts = declarators(declared)
                kept = [part for part in parts if re.match(r"\**(\w+)", part).group(1) not in renamed]
                if kept:
                    # (a value of a declaration reads them too: the number a call takes for itself, result_x)
                    kept = [pattern.sub(lambda match: renamed[match.group(0)], part) for part in kept]
                    out.append(f"{declared.group(1)}{base} {', '.join(kept)};")
                continue
            line = pattern.sub(lambda match: renamed[match.group(0)], line)
            if not re.fullmatch(r"\t+(\*?\w+) = \1;", line):
                out.append(line)
        lines = out
    return name_registers(unused(handed_back(lines, types, dropped)), parameters, reserved)


def handed_back(lines, types, dropped):
    """The marks of what a call only hands back, written: where what went in did not end up in one variable with what
    comes back, the copy before that call (but a number before an object: the leftover taken as never read so, and
    listed in 'dropped')."""
    def kind(name):
        found = types.get(name.lstrip("*"), "")
        return found[:-1] if name.startswith("*") and found.endswith("*") else found

    out = []
    for line in lines:
        match = HANDED.match(line)
        if not match:
            out.append(line)
            continue
        tab, after, before = match.groups()
        if after == before or after.startswith("ignored"):
            continue
        if kind(before) == kind(after):
            out.append(f"{tab}{after} = {before};")
        elif (kind(before), kind(after)) == ("structobject*", "uint32_t"):
            out.append(f"{tab}{after} = address_of({before});")
        elif (kind(before), kind(after)) == ("uint32_t", "structobject*"):
            dropped.append((HEAD.match(lines[0]).group(3), before, after))
        else:
            raise SystemExit(f"OBJECT_TYPES: {line.strip()}: a {kind(before)} handed back as a {kind(after)}")
    return out


def name_registers(lines, parameters, reserved):
    """A local still named after its register takes the name of what it comes from or goes to: a variable it is
    copied from, a callee's parameter it is passed to (parameters: each function's), a variable it is copied to."""
    head = HEAD.match(lines[0])
    own = {re.search(r"\w+$", parameter).group(0) for parameter in split(head.group(4)) if parameter != "void"}
    declared = [re.match(r"\**(\w+)", part).group(1) for line in lines if DECLARATION.match(line)
                for part in declarators(DECLARATION.match(line))[1]]
    renamed = {}
    for name in declared:
        if name in own or not REGISTER.fullmatch(name):
            continue
        body = [line for line in lines[2:] if not DECLARATION.match(line)]
        found = []
        for line in body:
            match = re.match(r"^\t+%s = (?:address_of\()?([a-z_]\w*)\)?;$" % name, line)
            if match:
                found.append(match.group(1))
        for by_address in (True, False):
            for line in body:
                for call in re.finditer(r"\b(\w+)\(", line):
                    if call.group(1) not in parameters:
                        continue
                    last = closing(line, call.end() - 1)
                    for index, argument in enumerate(split(line[call.end():last])):
                        if argument == ("&" + name if by_address else name):
                            found.append(re.sub(r"^p_", "", parameters[call.group(1)][index]))
        for line in body:
            match = re.match(r"^\t+\*?(?:p_)?([a-z_]\w*) = (?:pointer_to\()?%s\)?;$" % name, line)
            if match:
                found.append(match.group(1))
        taken = set(re.findall(r"\b[A-Za-z_]\w*\b", "\n".join(lines))) | set(renamed.values()) | reserved
        for wanted in found:
            if REGISTER.fullmatch(wanted) or wanted.startswith(("ignored", "result", "made_")) or wanted in KEYWORDS \
                    or wanted == "NULL":
                continue
            new, number = wanted, 2
            while new in taken:
                new, number = f"{wanted}_{number}", number + 1
            renamed[name] = new
            break
    if not renamed:
        return lines
    pattern = re.compile(VARIABLE % "|".join(map(re.escape, renamed)))
    return lines[:2] + [pattern.sub(lambda match: renamed[match.group(0)], line) for line in lines[2:]]


def safe_conversions(texts, header, untyped):
    """pointer_to() of anything that may be a number some result left (not an address by its own text) goes through
    pointer_if_any(): the same pointer wherever pointer_to() gives one, NULL where it stops the program. Returns
    (game.h's text, how many of each)."""
    sure = re.compile(r"address_of\(|LINKED\(|0x200000u \||[A-Za-z_]\w*_ADDRESS\b|0x[0-9A-F]+u?$|IO_PORTS\b")
    counts = {"conversions kept": 0, "conversions made safe": 0}
    for key, text in texts.items():
        lines = text.split("\n")
        name = None
        for index, line in enumerate(lines):
            match = HEAD.match(line)
            if match and lines[index + 1:index + 2] == ["{"]:
                name = match.group(3)
            if name in untyped:
                continue
            position = 0
            while True:
                found = re.compile(r"\bpointer_to\(").search(line, position)
                if found is None:
                    break
                argument = line[found.end():closing(line, found.end() - 1)]
                if sure.match(argument):
                    counts["conversions kept"] += 1
                    position = found.end()
                else:
                    counts["conversions made safe"] += 1
                    line = line[:found.start()] + "pointer_if_any(" + line[found.end():]
                    position = found.start() + len("pointer_if_any(")
            lines[index] = line
        texts[key] = "\n".join(lines)
    helper = ["/* pointer_to() for a number that may be no address: a value a call left as it was. NULL where pointer_to()",
              "   would stop the program. */",
              "static inline void *pointer_if_any(uint32_t address)", "{",
              "\tconst uint32_t area = (address >> 20) & 0xfu;", "",
              "\tif (area < 0x5u || area == 0x7u || area == 0xfu)",
              "\t\treturn pointer_to(address);", "\treturn NULL;", "}", ""]
    end = header.rindex("\n#endif")
    return header[:end] + "\n" + "\n".join(helper) + header[end:], counts


def unused(lines):
    """Without the variables nothing reads any more (an ignored result now a pointer's, a copy now of no use)."""
    body = "\n".join(line for line in lines[2:] if not DECLARATION.match(line))
    starts = []
    for line in lines:
        declared = DECLARATION.match(line)
        if declared:
            starts += [part.partition(" = ") for part in split(declared.group(3))]
    values = " ".join(value for _, _, value in starts)
    gone = set()
    for left, _, value in starts:
        name = re.match(r"\**(\w+)", left).group(1)
        if re.fullmatch(r"0u?|NULL|\*p_\w+", value) and not re.search(r"(?<![\w.>])%s\b" % name, body + " " + values):
            gone.add(name)
    out = []
    for line in lines:
        declared = DECLARATION.match(line)
        if declared and gone:
            base, parts = declarators(declared)
            kept = [part for part in parts if re.match(r"\**(\w+)", part).group(1) not in gone]
            if not kept:
                continue
            line = f"{declared.group(1)}{base} {', '.join(kept)};"
        out.append(line)
    return out


def functions_of(text):
    """[(start, end)] of the lines of each function of a text."""
    lines, found, begin = text.split("\n"), [], 0
    for index, line in enumerate(lines):
        if line == "}":
            for start in range(begin, index):
                if HEAD.match(lines[start]) and lines[start + 1] == "{":
                    found.append((start, index + 1))
                    break
            begin = index + 1
    return found


def plain_names(lines, reserved, apart, function):
    """A web's number off its local's name where the name without it is now free (a web that had the name is gone, or
    was put together with another): the passes after this one know the variables by name. 'apart' follows."""
    declared = []
    for line in lines[2:]:
        found = DECLARATION.match(line)
        if found:
            declared += [re.match(r"\**(\w+)", part).group(1) for part in declarators(found)[1]]
    text = "\n".join(lines)
    renamed = {}
    for name in sorted(declared, key=lambda name: (len(name), name)):
        made = re.fullmatch(r"(\w+?)_([2-9])", name)    # (a web's number; pen_15 is the game's)
        if not made or made.group(1) in reserved or made.group(1) in renamed.values():
            continue
        # (names numbered by the game, pens_1 pens_3 ..., are several of one base: theirs)
        if sum(bool(re.fullmatch(r"%s_\d+" % made.group(1), other)) for other in declared) > 1:
            continue
        if not re.search(r"(?<![\w.])(?<!->)%s\b" % made.group(1), text):
            renamed[name] = made.group(1)
    if not renamed:
        return lines
    pattern = re.compile(r"(?<![\w.])(?<!->)(?:%s)\b" % "|".join(map(re.escape, renamed)))
    for old, new in renamed.items():
        if (function, old) in apart:
            apart.discard((function, old))
            apart.add((function, new))
    return pattern.sub(lambda match: renamed[match.group(0)], text).split("\n")


def rewrite(texts, game_h, outside, siblings, allocators, untyped, ram_h, strict=False, taken=None):
    """Rewrites the functions' texts in place; returns (game.h's text, the counts)."""
    program = Program(texts, outside, allocators, untyped, strict,
                      re.findall(r"^static inline struct object \*(\w+)\(", game_h, re.M))
    typed = program.solve()
    if taken is not None:    # what became a pointer, and what stays a number that something reads as an object
        taken.extend(program.report(typed))
    writer = Writer(program, typed)
    parameters = {name: [parameter for _, parameter in function.params] for name, function in program.functions.items()}
    reserved = set(program.functions) | GLOBALS
    for text in (game_h, ram_h):
        reserved |= set(re.findall(r"^#define (\w+)", text, re.M))
        for names in re.findall(r"^extern [^;(]*?([\w\s,*\[\]]+);", text, re.M):
            reserved |= set(re.findall(r"[A-Za-z_]\w*", names))
    pieces, dropped = {}, []
    for function in program.functions.values():
        pieces.setdefault(function.key, []).append((function.span, writer.function(function)))
    for key, found in pieces.items():
        lines = texts[key].split("\n")
        for (start, end), written in sorted(found, reverse=True):
            lines[start:end] = written
        texts[key] = "\n".join(lines)
    header = game_h.split("\n")
    for index, line in enumerate(header):
        match = HEAD.match(line.rstrip(";"))
        if match and line.endswith(";") and match.group(3) in program.functions:
            header[index] = writer.head(program.functions[match.group(3)], line)

    def together(apart):
        """The webs of one type put together, but those of 'apart' ({(function, variable)})."""
        for key in pieces:
            lines = texts[key].split("\n")
            for start, end in sorted(functions_of(texts[key]), reverse=True):
                name = HEAD.match(lines[start]).group(3)
                if name not in program.untyped:
                    lines[start:end] = plain_names(merge(
                        lines[start:end], siblings.get(name, {}), dropped, parameters, reserved,
                        {variable for function, variable in apart if function == name}), reserved, apart, name)
            texts[key] = "\n".join(lines)
        writer.counts["numbers not copied"] = len(dropped)
        for function, before, after in sorted(dropped):
            print(f"types:      {function}: {before} (a number) not copied to {after} (an object)")
        return writer.counts

    return "\n".join(header), writer.counts, together
