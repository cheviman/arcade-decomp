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
    """The C of the pointer to the place 'value' is, NAME_ADDRESS or a sum with it as one term, of a table of 'loaded';
    None for any other."""
    found = terms(value)
    named = [term for term in found if term.endswith("_ADDRESS") and term[:-8] in loaded]
    if len(named) != 1 or (len(found) > 1 and weak(value)):
        return None
    found.remove(named[0])
    name = named[0][:-8]
    return f"{name}_data" if not found else f"record_at({name}_data, {' + '.join(found)})"


def joined(text, fields, loaded):
    """The two other ways a field takes a place: an offset stored and the table's address added to it at once, and a
    store by halves (set_halves32) of a name the big-endian host splits."""
    counts = {entry: 0 for entry in fields}
    for entry in fields:
        struct, path, _get, put = names(entry)
        member = re.escape(path)

        def added(found, entry=entry, struct=struct, put=put):
            indent, base, value, name = found.group(1), found.group(2), found.group(3), found.group(4)
            if name not in loaded or weak(value) or not of_struct(base, struct, text):
                return found.group(0)
            counts[entry] += 1
            return f"{indent}{put}({base}, record_at({name}_data, {value}));"

        text = re.sub(rf"^(\t+)([\w()]+)->{member} = ([^;\n]*);\n\1\2->{member} \+= (\w+)_ADDRESS;", added, text,
                      flags=re.M)

        def halves(found, entry=entry, struct=struct, put=put):
            base, value = found.group(1), found.group(2)
            pointer = place_of(value, loaded)
            if pointer is None or not of_struct(base, struct, text):
                return found.group(0)
            counts[entry] += 1
            return f"{put}({base}, {pointer});"

        text = re.sub(rf"\bset_halves32\(&([\w()]+)->{member}, ([^;\n]*)\);", halves, text)

        # (ordered against a place of the data: the two pointers into the one image)
        def ordered(found, entry=entry, struct=struct, get=_get):
            base, sign, name = found.group(1), found.group(2), found.group(3)
            if name not in loaded or not of_struct(base, struct, text):
                return found.group(0)
            counts[entry] += 1
            return f"(const uint8_t *){get}({base}) {sign} (const uint8_t *){name}_data"

        text = re.sub(rf"\(int32_t\)(\w+)->{member} (>=|<=|>|<) \(int32_t\)(\w+)_ADDRESS\b(?! *[-+*])", ordered,
                      text)
    return text, counts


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
        text, found = joined(text, fields, loaded)
        for entry, count in found.items():
            counts[entry] += count
        for entry, ctype in fields.items():
            struct, path, get, put = names(entry)
            # (from the last to the first, so that the places before one stay where they are)
            for start, end, base in reversed(accesses(text, struct, path)):
                before, after = text[:start], text[end:]
                argument = base
                call = f"{get}({argument})"
                new = None
                stored = re.match(r" = ([^;]*);", after)
                # (the field compared with a place of the data: the field's pointer)
                compared = re.match(r" ([=!]=) (\w+)_ADDRESS\b(?! *[-+*])", after)
                if compared is not None and compared.group(2) in loaded:
                    new = (start, end + compared.end(), f"{call} {compared.group(1)} {compared.group(2)}_data")
                elif stored is not None and re.search(r"(?:^|[;{}:)]|\belse)\s*$", before):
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


def records(texts, casts, tables):
    """A record of a table of 'tables' an unsigned count of bytes into it, read over the address's sum, by its pointer;
    casts: {record macro: type}. texts changed in place; returns how many."""
    total = 0

    def one(found):
        nonlocal total
        if found.group(1) not in casts or found.group(2) not in tables:
            return found.group(0)
        total += 1
        return f"((const {casts[found.group(1)]} *)record_at({found.group(2)}_data, {found.group(3)}))"

    for entry, text in texts.items():
        texts[entry] = re.sub(r"\b([A-Z][A-Z0-9_]*)\((\w+)_ADDRESS \+ (\w+(?:(?:->|\.)\w+)+)\)", one, text)
    return total


def copies(texts, labels, kept):
    """A string move out of a table of the data, by the table's pointer (game/support.h: copy_table); labels:
    {name: address}. The functions of 'kept' stay. texts changed in place; returns how many."""
    total = 0

    def one(found):
        nonlocal total
        what, backward, dest, name, added, count = found.groups()
        halves = what == "halfwords"
        if name not in labels or backward and not halves or halves and added:
            return found.group(0)
        if halves and labels[name] & 1:
            # (halfwords at an odd place of the data: their bytes, in the same order, which no processor faults on;
            # the data and the state never overlap, so the direction of the moves says nothing)
            if not re.fullmatch(r"(0x[0-9A-F]+|\d+)u", count):
                return found.group(0)
            total += 1
            return f"copy_table_bytes({dest}, (const uint8_t *){name}_data, {int(count[:-1], 0) * 2:#X}u)".replace("0X", "0x")
        total += 1
        table = f"(const {'uint16_t' if halves else 'uint8_t'} *){name}_data" + (f" + {added}" if added else "")
        call = f"copy_table_{'backward' if backward else what}"
        return f"{call}({dest}, {table}, {count})"

    for key, text in texts.items():
        if key not in kept:
            texts[key] = re.sub(r"\bmove_(halfwords|bytes)(_backward)?\(([^;\n]*?), (\w+)_ADDRESS(?: \+ (0x[0-9A-F]+)u)?, "
                                r"(\w+)\)", one, text)
    return total


def pointed(texts, labels, kept):
    """A pointer made from the number of a place of the data plus an offset, as the table's pointer plus the offset.
    An offset that could wrap below zero (a difference inside parentheses that no cast keeps positive) stays a
    number. texts changed in place; returns how many."""
    total = 0

    def terms(text):
        """The terms of a sum with their signs, or None."""
        made, depth, start, sign = [], 0, 0, "+"
        for at, char in enumerate(text):
            depth += {"(": 1, "[": 1, ")": -1, "]": -1}.get(char, 0)
            if not depth and char in "+-" and text[at - 1:at + 2] in (" + ", " - "):
                made.append((sign, text[start:at - 1]))
                sign, start = char, at + 2
            elif not depth and text[at - 1:at + 2] in (" | ", " & ", " ^ ", " ? "):
                return None
        return made + [(sign, text[start:])]

    def safe(term):
        cut = re.sub(r"\(u?int(?:8|16)_t\)\([^()]*\)", "0", term)
        return "~" not in cut and " - " not in cut

    def one(found):
        nonlocal total
        parts = terms(found.group(1))
        if parts is None or not all(safe(term) for _, term in parts):
            return found.group(0)
        bases = [index for index, (sign, term) in enumerate(parts)
                 if sign == "+" and term.endswith("_ADDRESS") and term[:-len("_ADDRESS")] in labels]
        if len(bases) != 1:
            return found.group(0)
        name = parts[bases[0]][1][:-len("_ADDRESS")]
        rest = parts[:bases[0]] + parts[bases[0] + 1:]
        if not rest or rest[0][0] != "+":
            return found.group(0)
        total += 1
        return f"(const uint8_t *){name}_data" + "".join(f" {sign} {term}" for sign, term in rest)

    call = re.compile(r"\brom_pointer\(((?:[^()]|\((?:[^()]|\((?:[^()]|\([^()]*\))*\))*\))*)\)(?![\[>.-])")
    for key, text in texts.items():
        if key not in kept:
            texts[key] = call.sub(one, text)
    return total


def places(texts, numbers, fields):
    """A field's ordered comparison with a number of memory.ROM_PLACES, as pointers; fields: {entry: C type}."""
    total = 0
    for entry in fields:
        struct, path, get, _put = names(entry)
        for number, (label, away) in numbers.items():
            for key, text in texts.items():
                texts[key], count = re.subn(
                    rf"\(int32_t\)(current_{struct})->{re.escape(path)} (>=|<=|>|<) 0x{number:X}\b",
                    rf"(const uint8_t *){get}(\1) \2 (const uint8_t *){label}_data {'-' if away < 0 else '+'} {abs(away)}", text)
                total += count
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
