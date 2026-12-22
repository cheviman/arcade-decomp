"""
Name:        object_links.py
Description: memory.OBJECT_LINKS: the links between objects (a halfword of a record that holds an object's place)
             read and written through inline accessors typed struct object *, and the same record reached as a
             player or an object without its address
Version:     0.1.0
Created:     22-12-2026
Modified:    22-12-2026
Author:      Sebastian Toyos

A link is found by what the C does with the halfword, never by the field's name: it is read into a place of the
holder's page (LINKED(address_of(object), object->child)) or written with an object's address. A field read or
written so gets its pair, object_child(object) and object_set_child(object, other); the bytes stay the
original's halfword. A field no code does either with is left as it is, whatever it holds. The original's FFFF
(no object) in a field with a pair is OBJECT_NONE.

The player and object variables the game keeps in one register point at records of one memory:
player_as_object(player) and object_as_player(object) are the same record seen as the other, which the C wrote
as OBJECT(address_of(player)) and pointer_to(address_of(object)).

The text of a function is rewritten; a form that is none of these stays as it was.
"""
import re

from . import memory

HOLDERS = {"object": "struct object *", "player": "struct player *"}
# (and the game's state, one record: its links' accessors take no holder)
STATE = "game"
NONE = "OBJECT_NONE"


def label(path):
    """The accessors' name of the field at 'path' (a field named object would hide behind the variables')
    player_object)."""
    return "linked_object" if path == "object" else path.replace(".", "_")


def split_arguments(text):
    """The arguments of a call's parentheses, or a list's, split at its own commas."""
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


def fields(ram_h, struct):
    """{path: C type} of the members of 'struct', the nested structures' by their names."""
    lines = ram_h.split("\n")
    start = lines.index(f"struct {struct}") + 2
    frames = [{}]
    for line in lines[start:]:
        text = line.strip()
        if text in ("struct", "union"):
            continue
        if text == "{":
            frames.append({})
            continue
        closed = re.fullmatch(r"\}\s*(\w*)(\[[^\]]*\])?;", text)
        if closed:
            members = frames.pop()
            if not frames:
                return members
            name, array = closed.group(1), closed.group(2)
            for path, ctype in members.items():
                key = path if not name else f"{name}.{path}"
                frames[-1][key] = ctype if not array else None
            continue
        member = re.fullmatch(r"(?:const )?((?:struct )?\w+) (\*?)(\w+)(\[[^\]]*\])?;", text)
        if member:
            ctype, star, name, array = member.groups()
            frames[-1][name] = None if array or star else ctype
    raise SystemExit(f"OBJECT_LINKS: struct {struct} has no end")


def closing(text, start):
    """The index of the parenthesis that closes the one at 'start'."""
    depth = 0
    for index in range(start, len(text)):
        depth += text[index] == "("
        depth -= text[index] == ")"
        if not depth:
            return index
    return -1


class Rewriter:
    def __init__(self, ram_h, game_h):
        self.fields = {struct: fields(ram_h, struct) for struct in (*HOLDERS, STATE)}
        self.globals = dict((name, f"struct {struct} *") for struct, name in
                            re.findall(r"^extern struct (\w+) \*(\w+);", game_h, re.M))
        self.signatures = {}
        for name, parameters in re.findall(r"^[\w \*]+?\b(\w+)\((.*)\);", game_h, re.M):
            found = [re.match(r"(.*?)(\w+)$", parameter) for parameter in split_arguments(parameters)]
            self.signatures[name] = [match.group(1).strip() if match else "" for match in found]
        self.links = {}     # (struct, path) -> {"read", "write"}
        self.casts = set()
        self.declared = set(self.globals)    # (every variable's name, which no accessor may hide behind)
        self.counts = {}

    def count(self, what):
        self.counts[what] = self.counts.get(what, 0) + 1

    def kind(self, expression, types):
        """'struct object *' or 'struct player *' for a variable or a conversion of one, else None."""
        if re.fullmatch(r"\w+", expression):
            found = types.get(expression, self.globals.get(expression))
            return found if found in HOLDERS.values() else None
        match = re.fullmatch(r"(OBJECT|PLAYER)\([\w>\-\.]+\)", expression)
        if match:
            return f"struct {match.group(1).lower()} *"
        match = re.fullmatch(r"(\w+?)_as_(object|player)\(.*\)", expression)
        if match and closing(expression, expression.index("(")) == len(expression) - 1:
            return f"struct {match.group(2)} *"
        match = re.fullmatch(r"(object|player)_(\w+)\(.*\)", expression)
        if match and any(struct == match.group(1) and label(path) == match.group(2)
                         for struct, path in self.links):
            return "struct object *"
        return None

    def cast(self, expression, held, wanted):
        if held == wanted:
            return expression
        source, target = held.split()[1], wanted.split()[1]
        name = f"{source}_as_{target}"
        self.casts.add((source, target))
        return f"{name}({expression})"

    def holder(self, expression, path, types):
        """(struct, holder) if 'expression'->'path' is a halfword of an object or a player, else None."""
        if expression == STATE and STATE not in types:
            struct = STATE
        else:
            held = self.kind(expression, types)
            if held is None:
                return None
            struct = held.split()[1]
        if self.fields[struct].get(path) not in ("uint16_t", "int16_t"):
            return None
        return struct, expression

    def access(self, struct, path, way):
        name = label(path)
        function = f"{struct}_{name}" if way == "read" else f"{struct}_set_{name}"
        if function in self.signatures:
            raise SystemExit(f"OBJECT_LINKS: the game has a function {function}")
        self.links.setdefault((struct, path), set()).add(way)
        return function

    HOLDER = r"((?:OBJECT|PLAYER|\w+_as_object)\([\w>\-\.]+\)|\b\w+)"
    LINK = HOLDER + r"->([\w\.]+)"

    def same_record(self, text, types):
        """OBJECT(address_of(P)) and pointer_to(address_of(P)) of a player or an object variable."""
        def as_object(match):
            held = self.kind(match.group(1), types)
            if held is None:
                return match.group(0)
            self.count("record")
            return self.cast(match.group(1), held, "struct object *")
        text = re.sub(r"\bOBJECT\(address_of\((\w+)\)\)", as_object, text)
        match = re.match(r"^(\t+)(\w+) = pointer_to\(address_of\((\w+)\)\);$", text)
        if match:
            tab, target, source = match.groups()
            wanted, held = self.kind(target, types), self.kind(source, types)
            if wanted and held:
                self.count("record")
                return f"{tab}{target} = {self.cast(source, held, wanted)};"
        return text

    def read_call(self, struct, holder, path):
        return f"{self.access(struct, path, 'read')}({'' if struct == STATE else holder})"

    def own_page(self, text, types):
        """pointer_to(LINKED(address_of(P), (uint16_t)address_of(Q))) of two records of the state is Q."""
        match = re.match(r"^(\t+)(\w+) = pointer_to\(LINKED\(address_of\((\w+)\), \(uint16_t\)address_of\((\w+)\)\)\);$",
                         text)
        if not match:
            return text
        tab, target, base, value = match.groups()
        wanted, held = self.kind(target, types), self.kind(value, types)
        if not (wanted and held and self.kind(base, types)):
            return text
        self.count("record")
        return f"{tab}{target} = {self.cast(value, held, wanted)};"

    def reads(self, text, types):
        def found(match):
            base, holder, path = match.group("base"), match.group("holder"), match.group("path")
            # (the page is the base's: a record of the state, whose links stay in its 64 KB)
            if self.kind(base, types) is None and not (re.fullmatch(r"\w+", base) and f"OBJECT({base})" == holder):
                return None
            return self.holder(holder, path, types)

        pattern = re.compile(r"LINKED\((?:address_of\((?P<base>\w+)\)|(?P<number>\w+)), (?P<holder>"
                             r"(?:OBJECT|PLAYER|\w+_as_object)\([\w>\-\.]+\)|\w+)->(?P<path>[\w\.]+)\)")
        position = 0
        while True:
            match = pattern.search(text, position)
            if match is None:
                return text
            position = match.start() + 1
            holder, path = match.group("holder"), match.group("path")
            if match.group("number") == "WORK_RAM":
                link = self.holder(holder, path, types)
            elif match.group("number"):
                number = match.group("number")
                link = self.holder(holder, path, types) if holder == f"OBJECT({number})" else None
            else:
                link = found(match)
            if link is None:
                continue
            before = text[:match.start()]
            if before.endswith("OBJECT("):
                read = self.read_call(link[0], holder, path)
                text = before[:-len("OBJECT(")] + read + text[match.end() + 1:]
                self.count("read")
                position = 0
                continue
            if not before.endswith("pointer_to("):
                continue
            start = len(before) - len("pointer_to(")
            end = match.end() + 1
            prefix = text[:start]
            assigned = re.match(r"^\t+(\w+) = $", prefix)
            if assigned:
                wanted = self.kind(assigned.group(1), types)
            else:
                wanted = self.argument_kind(text, start, end)
            if wanted is None:
                continue
            read = self.read_call(link[0], holder, path)
            text = prefix + self.cast(read, "struct object *", wanted) + text[end:]
            self.count("read")
            position = 0

    def argument_kind(self, text, start, end):
        """The record a call takes where text[start:end] is its whole argument, else None."""
        for match in re.finditer(r"\b(\w+)\(", text):
            if match.group(1) not in self.signatures or match.end() > start:
                continue
            last = closing(text, match.end() - 1)
            if last < end:
                continue
            position = match.end()
            for index, argument in enumerate(split_arguments(text[match.end():last])):
                position = text.index(argument, position)
                if position == start and position + len(argument) == end:
                    types = self.signatures[match.group(1)]
                    found = types[index] if index < len(types) else None
                    return found if found in HOLDERS.values() else None
                position += len(argument)
        return None

    def stores(self, text, types):
        match = re.match(r"^(\t+)" + self.LINK + r" = (\(uint16_t\))?address_of\((.*)\);$", text)
        if not match:
            return text
        tab, holder, path, _cast, value = match.groups()
        link = self.holder(holder, path, types)
        held = self.kind(value, types)
        if link is None or held is None:
            return text
        self.count("write")
        holder = "" if link[0] == STATE else f"{holder}, "
        return f"{tab}{self.access(link[0], path, 'write')}({holder}{self.cast(value, held, 'struct object *')});"

    def nones(self, text, types):
        def found(match):
            link = self.holder(match.group(1), match.group(2), types)
            if link is None or (link[0], match.group(2)) not in self.links:
                return match.group(0)
            self.count("none")
            return f"{match.group(1)}->{match.group(2)}{match.group(3)}{NONE}"
        return re.sub(self.LINK + r"( = | == | != )0xFFFFu\b", found, text)

    def function(self, lines, first_pass):
        """The function's lines rewritten; its variables' types from its head and declarations."""
        types = {}
        for line in lines:
            head = re.match(r"^(?:static )?[\w][\w \*]*?\b\w+\((.*)\)$", line)
            if head:
                for parameter in split_arguments(head.group(1)):
                    match = re.match(r"(.*?)(\w+)$", parameter)
                    if match:
                        types[match.group(2)] = match.group(1).strip()
                continue
            declared = re.match(r"^\t+(struct \w+ \*|u?int\d+_t |bool )(.*);$", line)
            if declared:
                for part in split_arguments(declared.group(2)):
                    name = re.match(r"\**(\w+)", part)
                    if name:
                        types[name.group(1)] = declared.group(1).strip()
        self.declared.update(types)
        out = []
        for line in lines:
            if first_pass:
                line = self.same_record(line, types)
                line = self.own_page(line, types)
                line = self.reads(line, types)
                line = self.stores(line, types)
            else:
                line = self.nones(line, types)
            out.append(line)
        return out

    def text(self, source, first_pass):
        lines = source.split("\n")
        out, start = [], 0
        for index, line in enumerate(lines):
            if line == "}":
                out += self.function(lines[start:index + 1], first_pass)
                start = index + 1
        return "\n".join(out + lines[start:])

    def definitions(self):
        lines = []
        if self.links:
            lines += ["/* the links between records: a halfword that holds where an object is, in its holder's page"
                      " (FFFF: none) */", f"#define {NONE} 0xFFFFu", ""]
        pair = memory.OBJECT_LINK_PAIR
        if pair:
            lines += ["/* a link is an object's place in the work RAM, its low 16 bits */",
                      "static inline struct object *object_from_link(uint16_t link)", "{",
                      "\treturn OBJECT(WORK_RAM | link);", "}", "",
                      "static inline uint16_t link_of_object(const struct object *object)", "{",
                      "\treturn (uint16_t)address_of(object);", "}", ""]

        def read(holder, path):
            if pair:
                return f"object_from_link({holder}->{path})"
            return f"pointer_to(LINKED({'WORK_RAM' if holder == STATE else f'address_of({holder})'}, {holder}->{path}))"

        def place(value):
            return f"link_of_object({value})" if pair else f"(uint16_t)address_of({value})"
        for struct, path in sorted(self.links):
            name = label(path)
            if struct == STATE:
                if "read" in self.links[struct, path]:
                    lines += [f"static inline struct object *{struct}_{name}(void)", "{",
                              f"\treturn {read(STATE, path)};", "}", ""]
                if "write" in self.links[struct, path]:
                    lines += [f"static inline void {struct}_set_{name}(const struct object *other)", "{",
                              f"\t{STATE}->{path} = {place('other')};", "}", ""]
                continue
            if "read" in self.links[struct, path]:
                lines += [f"static inline struct object *{struct}_{name}(const struct {struct} *{struct})", "{",
                          f"\treturn {read(struct, path)};", "}", ""]
            if "write" in self.links[struct, path]:
                lines += [f"static inline void {struct}_set_{name}(struct {struct} *{struct}, "
                          "const struct object *other)", "{",
                          f"\t{struct}->{path} = {place('other')};", "}", ""]
        for source, target in sorted(self.casts):
            lines += [f"/* the same record, read as a {target} */",
                      f"static inline struct {target} *{source}_as_{target}(struct {source} *{source})", "{",
                      f"\treturn (struct {target} *)(void *){source};", "}", ""]
        return lines


def rewrite(texts, ram_h, game_h):
    """Rewrites the functions' texts in place; returns (the lines game.h gets, the counts)."""
    rewriter = Rewriter(ram_h, game_h)
    for first_pass in (True, False):    # (FFFF is a link's "none" once every function has said which fields are links)
        for key, text in texts.items():
            texts[key] = rewriter.text(text, first_pass)
    if not rewriter.links:
        raise SystemExit("OBJECT_LINKS: no link between objects in the program")
    hidden = sorted(f"{struct}_{label(path)}" for struct, path in rewriter.links)
    hidden = sorted(set(hidden) & rewriter.declared)
    if hidden:
        raise SystemExit("OBJECT_LINKS: variables of the accessors' names: " + ", ".join(hidden))
    return rewriter.definitions(), rewriter.counts
