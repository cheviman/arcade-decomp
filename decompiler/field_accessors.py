"""
Name:        field_accessors.py
Description: memory.ROM_ACCESSORS: fields of the state that hold the address of a place of the program's data, read
             and written through a pair of generated functions that give and take a typed pointer
Version:     0.1.0
Created:     22-12-2026
Modified:    22-12-2026
Author:      Sebastian Toyos

The field's bytes keep the original's address at all times (other families store other things over them), so
nothing has to be kept in step: a store of another kind, a copy or a clear is of the bytes as they are. Only the
text of the C changes, in the places where it takes the field as a place of the data:
    RECORD(object->field)            object_field(object)           (a record of the field's type)
    RECORD(object->field + 0x4u)     (object_field(object) + n)     (whole records on)
    rom_pointer(object->field)       object_field(object)
    object->field = NAME_ADDRESS;    object_set_field(object, NAME_data);    (with bytes added, record_at)
"""
import re

FIXED = {"object": ("current_object", "first_object", "object_cursor", "last_object"),
         "player": ("current_player",), "game": ("game",)}


def names(entry):
    """(the structure, the member's path, the accessors' names) of "struct.member" or "object.family.member"."""
    struct, path = entry.split(".", 1)
    flat = path.replace(".", "_")
    return struct, path, f"{struct}_{flat}", f"{struct}_set_{flat}"


def closing(text, opening):
    """The place of the parenthesis that closes the one at 'opening'."""
    depth, place = 0, opening
    while True:
        depth += {"(": 1, ")": -1}.get(text[place], 0)
        if not depth:
            return place
        place += 1


def base_before(text, end):
    """The start of the primary expression that ends at 'end' (the X of X->member), or None."""
    place = end
    while place > 0:
        character = text[place - 1]
        if character in ")]":
            opener = "(" if character == ")" else "["
            depth = 0
            while True:
                place -= 1
                depth += {character: 1, opener: -1}.get(text[place], 0)
                if not depth:
                    break
        elif character.isalnum() or character == "_":
            place -= 1
        elif text[place - 2:place] == "->":
            place -= 2
        elif character == "." and place > 1 and (text[place - 2].isalnum() or text[place - 2] in ")]_"):
            place -= 1
        else:
            break
    return place if place < end else None


def of_struct(base, struct, text):
    """Whether 'base' is a pointer to a 'struct' in the function 'text'."""
    if base in FIXED.get(struct, ()) or base.startswith(f"{struct.upper()}("):
        return True
    # (declared alone, or one of a list: struct object *object = NULL, *object_2 = NULL;)
    return re.search(rf"\bstruct {struct} \*(?:const )?(?:\w+(?: = \w+)?, \*)*{re.escape(base)}\b", text) is not None


def accesses(text, struct, path):
    """(start, end, base) of every place in 'text' that reaches the member 'path' of a 'struct'."""
    found = []
    for match in re.finditer(rf"->{re.escape(path)}(?![\w\[.]|->)", text):
        start = base_before(text, match.start())
        if start is not None and of_struct(text[start:match.start()], struct, text):
            found.append((start, match.end(), text[start:match.start()]))
    return found


def place_of(value, loaded):
    """The C of the pointer to the place 'value' is, NAME_ADDRESS or with bytes added, of a table of 'loaded'; None
    for any other."""
    place = re.fullmatch(r"(\w+)_ADDRESS(?: \+ (.+))?", value)
    if place is None or place.group(1) not in loaded:
        return None
    if place.group(2) is None:
        return f"{place.group(1)}_data"
    if weak(value):
        return None
    return f"record_at({place.group(1)}_data, {place.group(2)})"


def terms(expression):
    """The terms of a sum at its own depth."""
    found, depth, last = [], 0, 0
    for place, character in enumerate(expression):
        depth += {"(": 1, "[": 1, ")": -1, "]": -1}.get(character, 0)
        if not depth and expression.startswith(" + ", place):
            found.append(expression[last:place])
            last = place + 3
    return found + [expression[last:]]


def weak(expression):
    """Whether 'expression' has an operator that binds less than +, or a minus, outside its parentheses."""
    outside = expression
    while True:
        less = re.sub(r"\([^()]*\)|\[[^\[\]]*\]", "", outside)
        if less == outside:
            return re.search(r"\?|\||&|<<|>>| - ", outside) is not None
        outside = less


def moved(expression, name):
    """record_at(name, bytes) where 'expression' is 'name' with bytes added, 'name' alone; None for any other."""
    found = terms(expression)
    if weak(expression):
        return None
    if found.count(name) != 1:
        return None
    found.remove(name)
    return name if not found else f"record_at({name}, {' + '.join(found)})"


def carriers(text, fields, loaded):
    """'text' with every variable of its own that only carries places of the data (given constant places or 0, then
    stored in a field of 'fields' or made a pointer of, with bytes added or not) as a pointer."""
    declaration = re.compile(r"^\t(uint32_t) ([^;(]*);\n", re.M)
    found = []
    for line in declaration.finditer(text):
        found += [item.split(" = ")[0].strip() for item in line.group(2).split(", ")]
    members = "|".join(re.escape(names(entry)[1]) for entry in fields)
    for name in found:
        # (comments blanked, same length: they name variables too)
        code = re.sub(r"/\*.*?\*/", lambda found: re.sub(r"[^\n]", " ", found.group()), text, flags=re.S)
        mention = rf"(?<![\w.>]){name}\b"
        uses = len(re.findall(mention, code))
        declared = [match for match in re.finditer(rf"(?<=[ ,]){name} = 0(?=[,;])", code)
                    if text[text.rfind("\n", 0, match.start()) + 1:].startswith("\tuint32_t ")]
        given = [match for match in re.finditer(rf"(?<![\w.>]){name} = ([^;,]+);", code)
                 if not text[text.rfind("\n", 0, match.start()) + 1:].startswith("\tuint32_t ")]
        if len(declared) != 1 or not given:
            continue
        places = [match.group(1) if match.group(1) == "0u" else place_of(match.group(1), loaded) for match in given]
        if None in places or all(place == "0u" for place in places):
            continue
        # (the other uses: (start, end, the new text), and how many mentions they hold)
        changes = [(match.start(1), match.end(1), "NULL" if place == "0u" else place)
                   for match, place in zip(given, places)]
        known = len(given) + 1
        for match in re.finditer(r"rom_pointer\(", code):
            end = closing(text, match.end() - 1)
            pointer = moved(text[match.end():end], name)
            if pointer is not None:
                changes.append((match.start(), end + 1, pointer))
                known += 1
        for match in re.finditer(r"mem_read32\(", code):
            end = closing(text, match.end() - 1)
            pointer = moved(text[match.end():end], name)
            if pointer is not None:
                changes.append((match.start(), end + 1, f"*(const uint32_t *){pointer}"))
                known += 1
        stored = 0
        for match in re.finditer(rf"->(?:{members}) = ([^;]*);", code):
            pointer = moved(match.group(1), name)
            if pointer is None:
                continue
            for entry in fields:
                struct, path, _get, put = names(entry)
                if not match.group(0).startswith(f"->{path} = "):
                    continue
                start = base_before(text, match.start())
                if start is not None and of_struct(text[start:match.start()], struct, text):
                    changes.append((start, match.end(), f"{put}({text[start:match.start()]}, {pointer});"))
                    known += 1
                    stored += 1
                    break
        # (a field compared with it: the field's pointer)
        for entry in fields:
            struct, path, get, _put = names(entry)
            for start, end, base in accesses(code, struct, path):
                if re.match(rf" [=!]= {name}\b", text[end:]):
                    changes.append((start, end, f"{get}({base})"))
                    known += 1
                    stored += 1
        if uses != known or known == len(given) + 1:
            continue
        for start, end, new in sorted(changes, reverse=True):
            text = text[:start] + new + text[end:]
        for line in declaration.finditer(text):
            items = line.group(2).split(", ")
            if f"{name} = 0" not in items:
                continue
            items.remove(f"{name} = 0")
            rest = f"\t{line.group(1)} {', '.join(items)};\n" if items else ""
            text = text[:line.start()] + rest + f"\tconst void *{name} = NULL;\n" + text[line.end():]
            break
    return text


def rewrite(texts, fields, casts, sizes, loaded, kept=()):
    """'texts' with every field of 'fields' ({entry: C type}) through its accessors; casts: {macro: C type} of the
    macros over data_at, sizes: {C type: bytes}, loaded: the names of the tables the loader gives. Returns the
    number of places changed, by entry. The functions named in 'kept' are left as they are."""
    counts = {entry: 0 for entry in fields}
    for function, text in texts.items():
        header = re.search(r"\b(\w+)\([^\n]*\)\n\{", text)
        if header is not None and header.group(1) in kept:
            continue
        text = carriers(text, fields, loaded)
        for entry, ctype in fields.items():
            struct, path, get, put = names(entry)
            # (from the last to the first, so that the places before one stay where they are)
            for start, end, base in reversed(accesses(text, struct, path)):
                before, after = text[:start], text[end:]
                argument = base
                call = f"{get}({argument})"
                new = None
                stored = re.match(r" = ([^;]*);", after)
                if stored is not None and re.search(r"(?:^|[;{}:)]|\belse)\s*$", before):
                    pointer = place_of(stored.group(1), loaded)
                    if pointer is not None:
                        new = (start, end + stored.end(), f"{put}({argument}, {pointer});")
                else:
                    cast = re.search(r"\b(\w+)\($", before)
                    if cast is not None and cast.group(1) == "rom_pointer" and after.startswith(")"):
                        # (only into a variable of the field's type: any other takes the number as before)
                        target = re.search(r"(\w+) = $", before[:cast.start()])
                        if target is not None and re.search(rf"\b{re.escape(ctype)} \*(?:const )?{target.group(1)}\b", text):
                            new = (cast.start(), end + 1, call)
                    elif cast is not None and casts.get(cast.group(1)) == ctype:
                        moved = re.match(r"(?: ([-+]) (0x[0-9A-F]+|\d+)u?)?\)", after)
                        if moved is not None:
                            if moved.group(1) is None:
                                new = (cast.start(), end + moved.end(), call)
                            else:
                                distance, size = int(moved.group(2), 0), sizes.get(ctype)
                                if size and not distance % size:
                                    new = (cast.start(), end + moved.end(),
                                           f"({call} {moved.group(1)} {distance // size})")
                if new is None:
                    continue
                text = text[:new[0]] + new[2] + text[new[1]:]
                counts[entry] += 1
        texts[function] = text
    return counts


def either(texts, sites):
    """The pointers of 'sites' ({(function, variable)}), whose address can be of the program's data, of the work RAM
    or whatever a record never written holds, made with data_at(), which reads any of them as the original does:
    rom_pointer() takes the data's alone. Returns the number of places changed."""
    total = 0
    for function, text in texts.items():
        header = re.search(r"\b(\w+)\([^\n]*\)\n\{", text)
        for name, variable in sites:
            if header is not None and header.group(1) == name:
                text, count = re.subn(rf"(?<![\w.>]){variable} = rom_pointer\(", f"{variable} = data_at(", text)
                total += count
        texts[function] = text
    return total


def added(texts, labels, loaded):
    """[(address, name)] of the labels of the data ({name: address}) the C now reaches by a pointer: the loader has to
    give them too."""
    used = {name for text in texts.values() for name in re.findall(r"\b(\w+)_data\b", text)}
    return sorted((labels[name], name) for name in used if name in labels and name not in loaded)


def definitions(fields, counts, texts, split={}):
    """The accessors' C, for the header every file of the game includes."""
    lines = ["/* the fields that hold the address of a place of the program's data: their bytes keep the original's",
             "   address, and these give and take the pointer (memory.ROM_ACCESSORS) */"]
    used = {entry for entry in fields if any(f"{names(entry)[3]}(" in text for text in texts.values())}
    for entry, ctype in sorted(fields.items()):
        if not counts[entry] and entry not in used:
            continue
        struct, path, get, put = names(entry)
        # (a macro, so that rom_pointer names the function that reads the field)
        # (a name state_split.py reads by halves is read so here too: memory.STATE_HOST_SPLIT)
        halves = path.split(".")[-1] in split.get(struct, ())
        read = f"program_halves32(&({struct}_of)->{path})" if halves else f"({struct}_of)->{path}"
        write = (f"\tset_halves32(&{struct}_of->{path}, address_of(place));" if halves
                 else f"\t{struct}_of->{path} = address_of(place);")
        lines += [f"#define {get}({struct}_of) ((const {ctype} *)rom_pointer({read}))",
                  "",
                  f"static inline void {put}(struct {struct} *{struct}_of, const void *place)",
                  "{",
                  write,
                  "}",
                  ""]
    return lines
