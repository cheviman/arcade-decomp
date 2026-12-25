"""
Name:        link_tests.py
Description: memory.LINK_TESTS: what the C asks of a link between objects and puts in one, said of the objects or by
             name, so that what a link holds is known to few places
Version:     0.3.0
Created:     22-12-2026
Modified:    22-12-2026
Author:      Sebastian Toyos

On the written .c, each form the same value as before (object_from_link and link_of_object give each other back for
every halfword):
  link_of_object(a) == link_of_object(b)    ->  a == b                        (!= the same)
  link_of_object(a) != 0xFFFFu              ->  ... != OBJECT_NONE
  x->child = OBJECT_NONE                    ->  object_set_no_child(x)        (game_set_no_wall_list())
  x->child == OBJECT_NONE                   ->  !object_has_child(x)
  (int16_t)x->child < 0                     ->  object_child_is_end(x)        (>= 0: !...)
  x->next = link_of_object(o)               ->  object_set_next(x, o)
  x->parent = y->parent, = game->group_leader -> object_set_parent(x, object_parent(y))
  x->draw_next = 0u                         ->  object_clear_draw_next(x)
  old_head = game->wall_list; game_set_wall_list(o); o->platform_list_next = old_head;
                                            ->  object_set_platform_list_next(o, game_wall_list()); game_set_...
memory.STATE_LINK_POINTERS then makes the links it names pointers, NULL for none (pointers()): their accessors, the
walks by pointer and a check that no other C names the halfword.
x and y are variables the function declares as struct object * (or current_object, or OBJECT(v)). A member that a
family keeps something else in by the same name (LINKS says which are read) is never matched by a number.
"""
import re
from collections import Counter

# the links of struct object (a name another family keeps a number in is left where the value is a number)
LINKS = ("child", "parent", "next", "previous", "draw_next", "hit_list_next", "platform_list_next", "platform")
ENDED = ("child", "hit_list_next", "platform_list_next")
HEADS = ("hitter_list", "touchable_list", "rider_list", "platform_list", "wall_list", "zone_list")
VARIABLES = ("group_leader",)    # (game's halfwords that hold an object's place, not a head)
MEMBERS = "|".join(LINKS)
NATURAL = "SONIC_NATURAL_LAYOUT"
PAIR = re.compile(r"\blink_of_object\((\w+)\) ([=!]=) link_of_object\((\w+)\)")
NONE = re.compile(r"(\blink_of_object\(\w+\) [=!]= )0xFFFFu\b")


class Unit:
    def __init__(self, counts, wanted):
        self.counts, self.wanted = counts, wanted
        self.results = {}    # {function that handed back a list's old head: (head, the type it handed it as)}

    def use(self, owner, member, way):
        """The accessor's name, and that game.h needs it."""
        name = {"read": f"{owner}_{member}", "set": f"{owner}_set_{member}", "none": f"{owner}_set_no_{member}",
                "has": f"{owner}_has_{member}", "end": f"{owner}_{member}_is_end",
                "clear": f"{owner}_clear_{member}"}[way]
        self.wanted[owner, member, way] = name
        self.counts[way] += 1
        return name

    def function(self, text):
        objects = {"current_object"}
        for names in re.findall(r"(?m)^\t+struct object (\*.*);$", text):
            objects |= set(re.findall(r"\*(\w+)", names))
        head = re.match(r"(?:.|\n)*?^[\w][\w \*]*?\b\w+\((.*)\)\n\{", text, re.M)
        if head:
            objects |= set(re.findall(r"struct object \*(\w+)", head.group(1)))
        record = r"(?:\b(?:" + "|".join(sorted(objects)) + r")\b|OBJECT\(\w+\))"
        link = rf"(?<![\w>.])(?P<holder>{record})->(?P<member>{MEMBERS})\b"

        def pair(match):
            self.counts["objects compared"] += 1
            return f"{match[1]} {match[2]} {match[3]}"

        def none(match):
            self.counts["none compared"] += 1
            return match[1] + "OBJECT_NONE"

        text = NONE.sub(none, PAIR.sub(pair, text))
        text = self.pushes(text, objects)

        def store(match):
            holder, member, value = match["holder"], match["member"], match["value"]
            tab = match["tab"]
            if value == "OBJECT_NONE" or value == "0xFFFFu":
                return f"{tab}{self.use('object', member, 'none')}({holder});"
            if value == "0u":
                return f"{tab}{self.use('object', member, 'clear')}({holder});"
            found = re.fullmatch(r"link_of_object\((.*)\)", value)
            if found and found[1].count("(") == found[1].count(")"):
                return f"{tab}{self.use('object', member, 'set')}({holder}, {found[1]});"
            found = re.fullmatch(link.replace("holder", "other").replace("member", "of"), value)
            if found:
                read = self.use("object", found["of"], "read")
                return f"{tab}{self.use('object', member, 'set')}({holder}, {read}({found['other']}));"
            found = re.fullmatch(r"game->(\w+)", value)
            if found and found[1] in VARIABLES:
                read = self.use("game", found[1], "read")
                return f"{tab}{self.use('object', member, 'set')}({holder}, {read}());"
            return match[0]

        text = re.sub(rf"(?m)^(?P<tab>\t+){link} = (?P<value>[^;=]+);$", store, text)

        def head_none(match):
            return f"{match[1]}{self.use('game', match[2], 'none')}();"

        text = re.sub(rf"(?m)^(\t+)game->({'|'.join(HEADS)}) = OBJECT_NONE;$", head_none, text)

        def has(match):
            name = self.use("object", match["member"], "has")
            return f"{'!' if match['sign'] == '==' else ''}{name}({match['holder']})"

        text = re.sub(rf"{link} (?P<sign>[=!]=) OBJECT_NONE\b", has, text)

        def end(match):
            name = self.use("object", match["member"], "end")
            return f"{'' if match['sign'] == '<' else '!'}{name}({match['holder']})"

        ended = link.replace(MEMBERS, "|".join(ENDED))
        text = re.sub(rf"\(int16_t\){ended} (?P<sign><|>=) 0\b", end, text)

        def head_end(match):
            name = self.use("game", match[1], "end")
            return f"{'' if match[2] == '<' else '!'}{name}()"

        text = re.sub(rf"\(int16_t\)game->({'|'.join(HEADS)}) (<|>=) 0\b", head_end, text)

        # (a loop that steps 'link' along a list)
        if re.search(rf"\blink = \w+->(?:{'|'.join(ENDED)})\b", text):
            def stepped(match):
                self.counts["loop end"] += 1
                self.wanted["link", "", "end"] = "link_is_end"
                return f"{'' if match[1] == '<' else '!'}link_is_end(link)"

            text = re.sub(r"\(int16_t\)link (<|>=) 0\b", stepped, text)
        return text

    def pushes(self, text, objects):
        """An object put at the head of a list: the old head kept in a local, the head set, the object's link set."""
        pattern = re.compile(rf"(?m)^(\t+)(\w+) = game->({'|'.join(HEADS)});\n"
                             r"\t+game_set_\3\((\w+)\);\n"
                             rf"\t+(\w+)->({'|'.join(ENDED)}) = \2;\n")
        while True:
            match = pattern.search(text)
            if not match or match[4] != match[5] or match[4] not in objects:
                return text
            tab, local, head, record, _, member = match.groups()
            read = self.use("game", head, "read")
            write = self.use("object", member, "set")
            text = text[:match.start()] + f"{tab}{write}({record}, {read}());\n{tab}game_set_{head}({record});\n" \
                + text[match.end():]
            self.counts["pushes"] += 1
            # (the old head handed back: no function of a list gives a link as a number, the caller that wants it
            # asks for the object's place)
            returned = re.search(rf"(?m)^\treturn (?:\((uint8_t)\))?{local};\n", text)
            if returned:
                signature = re.search(r"(?m)^(uint(?:8|16)_t) (\w+)\(void\)\n\{", text)
                if not signature or len(re.findall(rf"\b{local}\b", text)) != 2:
                    stop(f"'{local}' keeps a list's old head and is used in another way")
                self.results[signature[2]] = (head, returned[1] or signature[1])
                text = text[:returned.start()] + text[returned.end():]
                text = text.replace(signature[0], f"void {signature[2]}(void)\n{{", 1)
            # (the local's declaration, when nothing else names it)
            if len(re.findall(rf"\b{local}\b", text)) == 1:
                text = re.sub(rf"(?m)^\tuint16_t {local} = 0;\n(?:\n(?=\t))?", "", text)
            else:
                stop(f"'{local}' keeps a list's old head and is read after the push")


def definition(owner, member, way, name):
    if owner == "link":
        return ["/* a link with bit 15 set is no object's: none (FFFF), or the end of a list */",
                f"static inline bool {name}(uint16_t link)", "{", "\treturn (int16_t)link < 0;", "}"]
    place = f"game->{member}" if owner == "game" else f"object->{member}"
    one = "" if owner == "game" else "struct object *object"
    const = "" if owner == "game" else "const struct object *object"
    if way == "read":
        head = f"static inline struct object *{name}({const or 'void'})"
        body = f"return object_from_link({place});"
    elif way == "set":
        head = f"static inline void {name}({one + ', ' if one else ''}const struct object *other)"
        body = f"{place} = link_of_object(other);"
    elif way == "none":
        head = f"static inline void {name}({one or 'void'})"
        body = f"{place} = OBJECT_NONE;"
    elif way == "clear":
        head = f"static inline void {name}({one or 'void'})"
        body = f"{place} = 0u;"
    elif way == "has":
        head = f"static inline bool {name}({const or 'void'})"
        body = f"return {place} != OBJECT_NONE;"
    else:
        head = f"static inline bool {name}({const or 'void'})"
        body = f"return (int16_t){place} < 0;"
    return [head, "{", f"\t{body}", "}"]


def pointer_accessors(owner, member, stored):
    """The accessors of a link of memory.STATE_LINK_POINTERS, {name: C lines}: struct object *, NULL for none. In
    the natural layout the pointer holds it, and nothing writes the halfword: the projection makes it (a record's,
    which other names of the record share, is told what was written over what)."""
    state = stored    # (the state's own: its halfword has no other use)
    record = "" if state else "struct object *object"
    place = f"game->{member}" if state else f"object->{member}"
    pointer = f"{place}_pointer"
    name = f"{owner}_{member}"
    prefix = f"{owner}_set_{member}"
    read = f"return {place} == OBJECT_NONE ? NULL : object_from_link({place});"
    write = f"{place} = other ? link_of_object(other) : OBJECT_NONE;"
    found = {name: [f"static inline struct object *{name}({'void' if state else 'const ' + record})", "{",
                    f"#if {NATURAL}", f"\treturn {pointer};", "#else", f"\t{read}", "#endif", "}"]}
    told = [] if state else [f"\ts32_state_link_written(&{place}, &{pointer}, sizeof {place});"]
    found[prefix] = [f"static inline void {prefix}({record + ', ' if record else ''}struct object *other)", "{",
                     f"#if {NATURAL}", f"\t{pointer} = other;", *told, "#else", f"\t{write}", "#endif", "}"]
    found[f"{name}_is_end"] = [f"static inline bool {name}_is_end({'void' if state else 'const ' + record})", "{",
                               f"\treturn {name}({'' if state else 'object'}) == NULL;", "}"]
    found[f"{owner}_set_no_{member}"] = [f"static inline void {owner}_set_no_{member}({record or 'void'})", "{",
                                         f"\t{prefix}({'' if state else 'object, '}NULL);", "}"]
    if not state:
        found[f"{owner}_has_{member}"] = [f"static inline bool {owner}_has_{member}(const {record})", "{",
                                          f"\treturn {name}(object) != NULL;", "}"]
        # (a cleared object's link is the halfword 0: the first object, not the end)
        found[f"{owner}_clear_{member}"] = [f"static inline void {owner}_clear_{member}({record})", "{",
                                            f"\t{place} = 0u;", f"#if {NATURAL}",
                                            f"\t{pointer} = object_from_link(0u);",
                                            f"\ts32_state_link_cleared(&{place}, sizeof {place});", "#endif", "}"]
    return found


def walks(text, heads, members, counts):
    """The walks of the pointer lists, by pointer: the loop that steps a halfword, and the variables LINKED makes a
    record's number in."""
    head, member = "|".join(heads), "|".join(members)

    text = re.sub(rf"(?m)^(\t+)for \((\w+) = game->({head}); \2 >= 0; \2 = (\w+)->({member})\)\n\t+\{{\n"
                  r"\t+\4 = object_from_link\(\2\);\n",
                  lambda match: loop_of(match, counts), text)
    steps = set()

    def step(match):
        steps.add(match[1])
        if match[2]:
            return f"{match[1]} = game_{match[2]}();"
        holder = match[3] or match[1]
        return f"{match[1]} = object_{match[4]}({holder});"

    text = re.sub(rf"\b(\w+) = LINKED\(\1, (?:game->({head})|(?:OBJECT\(\1\)|(\w+))->({member}))\);", step, text)
    for name in sorted(steps):
        text = re.sub(rf"\(int16_t\){name} >= 0\b", f"{name} != NULL", text)
        text = re.sub(rf"\(int16_t\){name} < 0\b", f"{name} == NULL", text)
        text = re.sub(rf"\bpointer_if_any\({name}\)", name, text)
        uses = re.sub(rf"(?ms)/\*.*?\*/|^\tuint32_t [^\n]*;$", "", text)
        uses = re.sub(rf"\bOBJECT\({name}\)|\b{name} = (?:game_(?:{head})\(\)|object_(?:{member})\((?:OBJECT\({name}\)|\w+)\));"
                      rf"|\b{name} [!=]= NULL\b|->platform = {name};|(?m:^\t+{name} = 0x[0-9A-F]+u;$)"
                      rf"|\bcheck_hit\({name}, ", "", uses)
        if re.search(rf"(?<![\w>.])(?<!struct ){name}\b", uses):
            stop(f"'{name}' walks a pointer list and is used as a number too: "
                 + str([line for line in uses.splitlines() if re.search(rf"(?<![\w>.])(?<!struct ){name}\b", line)]))
        text = re.sub(rf"(?m)^\t+{name} = 0x[0-9A-F]+u;\n", "", text)
        text = re.sub(rf"(?m)^(\t+)(\w+)->platform = {name};$", rf"\1object_set_platform(\2, {name});", text)
        text = re.sub(rf"\bOBJECT\({name}\)", name, text)
        text, found = re.subn(rf"(?m)^(\tuint32_t (?:.*, )?){name} = 0(, |;)",
                              lambda match: match[1] + ("" if match[2] == ", " else ";"), text)
        if found != 1:
            stop(f"no declaration of '{name}' to retype")
        text = re.sub(r"(?m)^\tuint32_t ?;\n", "", text.replace(", ;", ";"))
        text, found = re.subn(r"(?m)^(\tstruct object \*.*);$", rf"\1, *{name} = NULL;", text, count=1)
        if not found:
            stop(f"no struct object * declaration to put '{name}' in")
        counts["pointer variables"] += 1

    # (a walk that ends where the next object's address would be a list's end)
    def ended(match):
        if not re.search(rf"\b{match[1]} = object_(?:{member})\(", text):
            return match[0]
        counts["pointer walks"] += 1
        return f"while ({match[1]} != NULL);"

    text = re.sub(r"while \(\(int16_t\)address_of\((\w+)\) >= 0\);", ended, text)
    if counts["pointer walks"]:
        for local in re.findall(r"(?m)^\t+int16_t (\w+) = 0;$", text):
            if len(re.findall(rf"\b{local}\b", text)) == 1:
                text = re.sub(rf"(?m)^\t+int16_t {local} = 0;\n", "", text)
                text = re.sub(r"(?m)^\{\n\n(?=\t)", "{\n", text)
    return text


def loop_of(match, counts):
    tab, _, name, record, link = match.groups()
    counts["pointer walks"] += 1
    return f"{tab}for ({record} = game_{name}(); {record} != NULL; {record} = object_{link}({record}))\n{tab}{{\n"


def stop(reason):
    raise SystemExit(f"STATE_LINK_POINTERS: {reason}")


def check(out_dir, heads, members):
    """No C but the accessors names a pointer link's halfword: a raw access would leave the pointer behind."""
    names = "|".join([*heads, *members])
    raw = re.compile(rf"->(?:{names})\b(?!\()|\b(?:{names})_ADDRESS\b|offsetof\([^()]*, (?:{names})\)")
    # (and no number of a pointer that may be NULL)
    numbers = re.compile(rf"\b(?:address_of|link_of_object)\((?:game|object)_(?:{names})\(")
    for path in sorted(out_dir.rglob("*.c")):
        if "sound" in path.parts or path.name in ("table.c", "projection.c"):
            continue
        source = path.read_text(encoding="ascii")
        if numbers.search(source):
            stop(f"{path.name}: {numbers.search(source)[0]}")
        for number, line in enumerate(path.read_text(encoding="ascii").splitlines(), 1):
            if raw.search(re.sub(r"/\*.*?\*/|//.*", "", line)) and not line.startswith(("/*", "   ")):
                stop(f"{path.name}:{number}: {line.strip()}")


def family_numbers(text, members, numbers, counts):
    """memory.STATE_LINK_NUMBERS: a number stored in a link's halfword of an object that was just given a family's
    handler is the family's own member of those bytes."""
    for function, field in numbers.items():
        pattern = re.compile(rf"(object_set_handler\((\w+), {function}\);\n(?:\t+\2->[\w.]+ = [^;\n]*;\n)*?\t+\2->)"
                             rf"(?:{'|'.join(members)})\b(?= = )")
        text, found = pattern.subn(rf"\g<1>{field}", text)
        counts["a family's numbers"] += found
    return text


def data_accessors(family, member, kind, expression):
    """The accessors of a record's pointer into the program's data, as pointer_accessors(): 'expression' reads it from
    the bytes of the RAM layout, the setter stores the address there."""
    name, setter = f"object_{family}_{member}", f"object_set_{family}_{member}"
    place, pointer = f"object_of->{family}.{member}", f"object_of->{member}_pointer"
    return [f"static inline {kind}{name}(const struct object *object_of)", "{",
            f"#if {NATURAL}", f"\treturn {pointer};", "#else", f"\treturn {expression};", "#endif", "}", "",
            f"static inline void {setter}(struct object *object_of, {kind}place)", "{",
            f"#if {NATURAL}", f"\t{pointer} = place;",
            f"\ts32_state_link_written(&{place}, &{pointer}, sizeof {place});",
            "#else", f"\tset_halves32(&{place}, address_of(place));", "#endif", "}", ""]


def data_links(out_dir, text, member, kind, counts):
    """A record's pointer into the program's data (an entry of memory.STATE_LINK_POINTERS with a type): game.h's
    accessors of every family that names it take the pointer, and a step past a record's last field is the next
    record. Gives game.h's text and the accessors to add."""
    lines, families = [], []
    pattern = re.compile(rf"(?m)^#define object_(\w+?)_{member}\(object_of\) "
                         rf"(\(\((?:{re.escape(kind.strip())}|const void \*)\)[^\n]*)\n")
    for match in list(pattern.finditer(text)):
        family = match[1]
        families.append(family)
        expression = f"({kind.strip()})rom_pointer(program_halves32(&object_of->{family}.{member}))"
        if f"(&(object_of)->{family}.{member})" not in match[2]:
            stop(f"object_{family}_{member} reads another way")
        lines += data_accessors(family, member, kind, expression)
    if not families:
        stop(f"game.h has no accessor of {member}")
    text = pattern.sub("", text)
    for family in families:
        text, found = re.subn(rf"(?ms)^static inline void object_set_{family}_{member}\([^\n]*\)\n\{{\n.*?^\}}\n\n?",
                              "", text)
        if found != 1:
            stop(f"{found} setters of object_{family}_{member}")
        counts["data pointer accessors"] += 2

    record = re.fullmatch(r"const struct (\w+) \*", kind.strip())[1]
    body = re.search(rf"(?ms)^struct {record}\n\{{\n(.*?)^\}};", (out_dir / "ram.h").read_text(encoding="ascii"))[1]
    last = re.findall(r"(?m)^\s+u?int16_t (\w+);", body)[-1]
    step = re.compile(rf"set_halves32\(&(\w+)->(\w+)\.{member}, address_of\(&(\w+)->{last}\) \+ 2u\);")

    def stepped(match):
        holder, family, place = match[1], match[2], match[3]
        counts["data pointer steps"] += 1
        return f"object_set_{family}_{member}({holder}, {place} + 1);"

    for path in sorted(out_dir.rglob("*.c")):
        if "sound" in path.parts or path.name in ("table.c", "projection.c", "coins.c", "board_memory_tests.c"):
            continue
        source = path.read_text(encoding="ascii")
        out = step.sub(stepped, source)
        if out != source:
            path.write_text(out, encoding="ascii")
        for number, line in enumerate(re.sub(r"(?s)/\*.*?\*/", "", out).splitlines(), 1):
            if re.search(rf"(?:->|\.){member}\b(?!\()", line):
                stop(f"{path.name}: {line.strip()}")
    return text, lines


def pointers(out_dir, links, state, numbers={}):
    """memory.STATE_LINK_POINTERS over the C that rewrite() left; returns the counts."""
    counts = Counter()
    heads = links.get(state, ())
    members = tuple(name for struct, names in links.items() if struct != state for name in names
                    if isinstance(name, str))
    for path in sorted(out_dir.rglob("*.c")):
        if "sound" in path.parts or path.name in ("table.c", "projection.c", "coins.c", "board_memory_tests.c"):
            continue
        source = path.read_text(encoding="ascii")
        out = "".join(walks(family_numbers(part, members, numbers, counts), heads, members, counts)
                      for part in re.split(r"(?m)(?<=^\}\n)", source))
        if out != source:
            path.write_text(out, encoding="ascii")
    header = out_dir / "game.h"
    text = header.read_text(encoding="ascii")
    lines = []
    for struct, names in links.items():
        for member in names:
            if not isinstance(member, str):    # (a pointer into the program's data)
                text, added = data_links(out_dir, text, member[0], member[1], counts)
                lines += added
                continue
            owner = "game" if struct == state else struct
            for name, definition_lines in pointer_accessors(owner, member, struct == state).items():
                text, found = re.subn(rf"(?ms)^static inline [\w \*]*?\b{name}\([^\n]*\)\n\{{\n.*?^\}}\n\n?", "",
                                      text)
                counts["pointer accessors"] += 1
                lines += definition_lines + [""]
    if members:
        lines = [f"#if {NATURAL}", "/* (projection.c) */",
                 "void s32_state_link_written(const void *member, const void *pointer, uint32_t length);",
                 "void s32_state_link_cleared(const void *member, uint32_t length);", "#endif", ""] + lines
    end = text.rindex("\n#endif")
    header.write_text(text[:end] + "\n" + "\n".join(lines) + text[end:], encoding="ascii")
    check(out_dir, heads, members)
    return counts


def callers(out_dir, function, head, kind, counts):
    """A caller that took the old head a list function handed back: the original's place of that object, asked for
    before the call (runtime's object_original_place, 0 in a build that is not the tests')."""
    for path in sorted(out_dir.rglob("*.c")):
        if "sound" in path.parts or path.name in ("table.c", "projection.c"):
            continue
        source = path.read_text(encoding="ascii")
        text, found = re.subn(rf"(?m)^(\t+)(\w+) = {function}\(\);$",
                              rf"\1\2 = ({kind})object_original_place(game_{head}());\n\1{function}();", source)
        if found:
            path.write_text(text, encoding="ascii")
            counts["old heads asked for"] += found
        code = re.sub(r"(?s)/\*.*?\*/", "", text)
        for line in code.splitlines():
            if re.search(rf"\b{function}\(", line) and not re.fullmatch(rf"\t+{function}\(\);|void {function}\(void\)", line):
                stop(f"{path.name}: {line.strip()}: a use of {function} this pass does not know")


def rewrite(out_dir):
    """Rewrites the written .c files and gives game.h the accessors it lacks; returns the counts."""
    counts, wanted = Counter(), {}
    unit = Unit(counts, wanted)
    for path in sorted(out_dir.rglob("*.c")):
        if "sound" in path.parts or path.name in ("table.c", "projection.c", "coins.c", "board_memory_tests.c"):
            continue
        source = path.read_text(encoding="ascii")
        # (a function's text ends at its closing brace in the first column)
        out = "".join(unit.function(part) for part in re.split(r"(?m)(?<=^\}\n)", source))
        if out != source:
            path.write_text(out, encoding="ascii")
    header = out_dir / "game.h"
    for function, (head, kind) in sorted(unit.results.items()):
        callers(out_dir, function, head, kind, counts)
    text = header.read_text(encoding="ascii")
    for function in unit.results:
        text, found = re.subn(rf"(?m)^uint(?:8|16)_t {function}\(void\);$", f"void {function}(void);", text)
        if found != 1:
            stop(f"no prototype of {function} in game.h")
    lines = []
    for (owner, member, way), name in sorted(wanted.items()):
        if not re.search(rf"^static inline [\w \*]*?\b{name}\(", text, re.M):
            lines += definition(owner, member, way, name) + [""]
    end = text.rindex("\n#endif")
    header.write_text(text[:end] + "\n" + "\n".join(lines) + text[end:], encoding="ascii")
    return counts
