# license:BSD-3-Clause
# copyright-holders:Sebastian Toyos
"""
Name:        sound_rules.py
Description: general rules over the sound program's C: state and data reached by address as arrays and tables, and
             parameters, pages and locals nothing needs
Version:     0.1.0
Created:     22-12-2026
Modified:    22-12-2026
Author:      Sebastian Toyos

Over the C's text, one statement a line, before the profile's own lines (z80/rewrites.py) but for the last one; each is
off until the profile asks for it. None of them touches a timing call.

  state(texts, names, arrays)       game_profile.SOUND_STATE_ARRAYS
      {member: ("page", address)}      a queue of 256 bytes on its own page: an access through the page is member[index]
      {member: ("bytes", None)}        a local every one of whose values is member_ADDRESS (+ an offset), stepped only by
                                       ++ and read or written only as a byte, holds the index
      {member: ("words", None)}        a local set to member_ADDRESS + i + i (or (uint8_t)(i * 2u)) and used as that word
                                       is member[i]; the index is taken to be in the array, as the program takes it
      {member: ("records", MACRO)}     pointer_to(MACRO(n)) is &member[n]
  data(texts, names, runs, steps)   game_profile.SOUND_DATA_RUNS and SOUND_DATA_STEPS
      runs {table: accessor}           a table of links to runs of 16-bit words, read by run and place: accessor(run,
                                       place), which the runtime has
      steps {record: size}             a pointer to 'record' moved by n + n + ... (size times) is p += n
  parameters(texts, names)          game_profile.SOUND_DEAD_NAMES
      a page or a constant held in a local goes into the calls it is passed to; a parameter every caller gives the same
      number is that number in the function (a comparison of numbers left by it is settled); one read only as its low
      byte is a byte; one nothing reads goes, from the function, its calls and its prototype.
      Hands back {function: its parameters' text} for sound.h (header()).
  locals(texts)                     ... a local nothing reads goes, with what is put in it
"""
import re

from z80 import screens

PURE = {"address_of", "rom_pointer", "pointer_to", "IN_PAGE", "sizeof", "SAMPLE_VOICE_ADDRESS", "FM_VOICE_ADDRESS",
        "uint8_t", "int8_t", "uint16_t", "int16_t", "uint32_t", "int32_t"}
NUMBER = re.compile(r"(?:0x[0-9A-Fa-f]+|\d+)u?\Z")
CONTROL = re.compile(r"(?:if|else|for|while|do|switch|case|default|return|break|continue|goto)\b|[{}]")


class Function:
    """One entry's text in parts: the comment and return type, the parameters, the declarations and the body's lines."""

    def __init__(self, text):
        found = screens.FUNCTION.match(text)
        if not found:
            raise SystemExit(f"sound_rules: a function it does not read: {text[:80]}")
        self.head = (found["comment"] or "") + found["returns"]
        self.name = found["name"]
        self.params = [] if found["params"] == "void" else found["params"].split(", ")
        self.declarations, self.body = screens.split_body(found["body"])

    def text(self):
        return (f"{self.head}{self.name}({', '.join(self.params) or 'void'})\n{{\n"
                + (self.declarations + "\n\n" if self.declarations else "") + "\n".join(self.body) + "\n}\n")

    def locals(self):
        return screens.local_names(self.declarations)

    def drop(self, name):
        self.declarations = screens.drop_local(self.declarations, name)


def read_all(texts):
    return {entry: Function(text) for entry, text in texts.items()}


def write_all(texts, functions):
    for entry, function in functions.items():
        texts[entry] = function.text()


def code(line):
    return re.sub(r"/\*.*?\*/", "", line).strip()


def indent(line):
    return len(line) - len(line.lstrip("\t"))


def mentions(name, text):
    return re.search(rf"(?<![\w.])(?<!->){name}\b", text) is not None


def assigned(line):
    """(variable, operator, value) when the line puts something in a plain variable."""
    found = re.match(r"(\w+) (=|\+=|-=|&=|\|=|\^=|<<=|>>=) (.*);$", code(line))
    if found:
        return found[1], found[2], found[3]
    found = re.match(r"(\w+)(\+\+|--);$", code(line))
    return (found[1], found[2], "") if found else None


def only_reads(value):
    """'value' changes nothing: no call but of the C's own ways of saying an address, no ++ nor --."""
    return "++" not in value and "--" not in value and all(word in PURE for word in re.findall(r"(\w+)\(", value))


def arguments(text, start):
    """(the arguments of the "(" at 'start', the place past its ")")."""
    depth, at, last, found = 0, start, start + 1, []
    while at < len(text):
        if text[at] in "([":
            depth += 1
        elif text[at] in ")]":
            depth -= 1
            if not depth:
                found.append(text[last:at].strip())
                return [each for each in found if each], at + 1
        elif text[at] == "," and depth == 1:
            found.append(text[last:at].strip())
            last = at + 1
        at += 1
    raise SystemExit(f"sound_rules: a parenthesis is not closed: {text}")


def calls(line, name):
    """[(start, end, [arguments])] of the calls of 'name' in the line, the last first."""
    out = []
    for match in re.finditer(rf"(?<![\w.>]){name}\(", line):
        found, end = arguments(line, match.end() - 1)
        out.append((match.start(), end, found))
    return out[::-1]


def region(body, at):
    """The end of what follows body[at] in its own block (the first line with less indent)."""
    level = indent(body[at])
    end = at + 1
    while end < len(body) and (not body[end] or indent(body[end]) >= level):
        end += 1
    return end


def changed(value, lines):
    """One of 'lines' puts something in what 'value' reads."""
    for word in set(re.findall(r"(?:sound->)?\b[a-z_]\w*\b", value)):
        if any(re.match(rf"{re.escape(word)}(?:\[[^=]*\])? *(?:[-+&|^]?=[^=]|\+\+|--)", code(line)) for line in lines):
            return True
    return False


# state

def state(texts, names, arrays):
    functions = read_all(texts)
    for function in functions.values():
        for member, (kind, extra) in arrays.items():
            if kind == "page":
                page_accesses(function, member, extra)
            elif kind == "bytes":
                byte_locals(function, member)
            elif kind == "words":
                word_locals(function, member)
            elif kind == "records":
                function.body = [re.sub(rf"pointer_to\({extra}\((\w+?)\)\)",
                                        lambda found: f"&sound->{member}[{found[1].rstrip('u')}]", line)
                                 for line in function.body]
            else:
                raise SystemExit(f"SOUND_STATE_ARRAYS: {member}: {kind}")
    write_all(texts, functions)


def page_accesses(function, member, page):
    at = rf"0x{page:04X}u"
    forms = (rf"\(uint16_t\)\({at} \| (?P<index>\w[\w\->]*)\)", rf"IN_PAGE\({at}, (?P<index>\w[\w\->]*)\)",
             rf"{at} \| (?P<index>\w[\w\->]*)", rf"(?P<index>\w[\w\->]*) \| {at}")
    for number, line in enumerate(function.body):
        for form in forms:
            line = re.sub(rf"z80_write8\({form}, (.*)\);", lambda f: f"sound->{member}[{f['index']}] = {f[2]};", line)
            line = re.sub(rf"z80_read8\({form}\)", lambda f: f"sound->{member}[{f['index']}]", line)
        function.body[number] = line


def byte_locals(function, member):
    base = f"{member}_ADDRESS"
    for name in function.locals():
        sets, other = [], []
        for number, line in enumerate(function.body):
            if not mentions(name, code(line)):
                continue
            put = assigned(line)
            if put and put[0] == name and put[1] == "=" and re.match(rf"{base}(?: \+ .*)?$", put[2]):
                sets.append(number)
            elif not (put and put[0] == name and put[1] == "++"):
                other.append(number)
        uses = rf"z80_(read|write)8\({name}\b"
        if not sets or any(len(re.findall(rf"(?<![\w.>]){name}\b", code(function.body[n])))
                           != len(re.findall(uses, code(function.body[n]))) for n in other):
            continue
        for number in other:
            line = re.sub(rf"z80_write8\({name}, (.*)\);", rf"sound->{member}[{name}] = \1;", function.body[number])
            function.body[number] = line.replace(f"z80_read8({name})", f"sound->{member}[{name}]")
            # (x = x | 1 as the C writes it elsewhere)
            function.body[number] = re.sub(rf"^(\t*)sound->{member}\[{name}\] = sound->{member}\[{name}\] ([|&]) (\w+);",
                                           rf"\1sound->{member}[{name}] \2= \3;", function.body[number])
        offsets = {}
        for number in sets:
            put = assigned(function.body[number])[2]
            offset = put[len(base) + 3:] if len(put) > len(base) else "0u"
            offsets[number] = offset[1:-1] if offset.startswith("(") and offset.endswith(")") else offset
            function.body[number] = "\t" * indent(function.body[number]) + f"{name} = {offsets[number]};"
        # an index that stands for itself all the way to where it is used is written there
        for number in reversed(sets):
            offset, end = offsets[number], region(function.body, number)
            end = max((n for n in range(number + 1, end) if f"[{name}]" in function.body[n]), default=number) + 1
            later = function.body[number + 1:end]
            if NUMBER.match(offset) or changed(offset, later) or any(assigned(line) and assigned(line)[0] == name
                                                                   for line in later):
                continue
            function.body[number + 1:end] = [line.replace(f"[{name}]", f"[{offset}]") for line in later]
            del function.body[number]


def word_locals(function, member):
    base = f"{member}_ADDRESS"
    number = 0
    while number < len(function.body):
        put = assigned(function.body[number])
        number += 1
        if not put or put[1] != "=" or not put[2].startswith(base + " + "):
            continue
        name, rest = put[0], put[2][len(base) + 3:]
        found = re.match(r"([\w\->]+) \+ \1$", rest) or re.match(r"\(uint8_t\)\((.+) \* 2u\)$", rest)
        if not found:
            continue
        index = found[1][1:-1] if found[1].startswith("(") else found[1]
        at = number - 1
        end = next((n for n in range(number, region(function.body, at))
                    if assigned(function.body[n]) and assigned(function.body[n])[0] == name), region(function.body, at))
        last = max((n for n in range(number, end) if mentions(name, code(function.body[n]))), default=number)
        # (what follows the last use may change the index)
        end = last + 1
        while end < len(function.body) and code(function.body[end]).startswith("z80_write8") \
                and mentions(name, code(function.body[end])):
            end += 1
        later = list(function.body[number:end])
        text = "\n".join(later)
        text = text.replace(f"z80_read16({name})", f"sound->{member}[{index}]")
        text = re.sub(rf"z80_write8\({name}, ([^\n]*)\);\n\t*z80_write8\(\(uint16_t\)\({name} \+ 1u\), ([^\n]*)\);",
                      lambda f: f"sound->{member}[{index}] = " + ("0u;" if f[1] == f[2] == "0u"
                                                                  else f"(uint16_t)({f[1]} | {f[2]} << 8);"), text)
        if mentions(name, text) or changed(index, later):
            continue
        function.body[at:end] = text.split("\n")
        number = at


# data

def data(texts, names, runs, steps):
    functions = read_all(texts)
    for function in functions.values():
        for record, size in steps.items():
            found = re.search(rf"struct {record} \*(\w+) = NULL", function.declarations)
            if not found:
                continue
            pointer = found[1]
            step = rf"{pointer} = rom_pointer\(address_of\({pointer}\)" + r" \+ (\w+)" + r" \+ \1" * (size - 1) + r"\);"
            function.body = [re.sub(step, rf"{pointer} += \1;", line) for line in function.body]
        if runs:
            table_runs(function, runs)
    write_all(texts, functions)


def table_runs(function, runs):
    body = function.body
    tables = "|".join(runs)
    start = 0
    while start < len(body):
        first = re.match(rf"(\w+) = (rom_pointer\()?({tables})_ADDRESS \+ \(uint8_t\)\(\((.+)\) \* 2u\)\)?;$",
                         code(body[start]))
        start += 1
        if not first:
            continue
        run, table, run_index = first[1], first[3], first[4]
        at = start - 1
        end = region(body, at)
        place = None    # (line, variable, index) of the run moved by the place
        for number in range(start, end):
            line = code(body[number])
            moved = re.match(rf"(\w+) = rom_pointer\({run}\[0\] \+ ([\w\->]+) \+ \2\);$", line) \
                or re.match(rf"(\w+) = \w+_RUNS\({run}\)\[0\] \+ ([\w\->]+) \+ \2;$", line)
            if moved:
                place = (number, moved[1], moved[2])
                break
        if not place:
            continue
        number, entry, index = place
        load = next((n for n in range(number + 1, end) if re.search(rf"\b{entry}\[0\]|\w+\({entry}\)\[0\]",
                                                                   code(body[n]))), None)
        if load is None or changed(run_index, body[start:load]) or changed(index, body[number + 1:load]):
            continue
        line = re.sub(rf"(?:\b\w+S\({entry}\)|\b{entry})\[0\]", f"{runs[table]}({run_index}, {index})", body[load])
        if mentions(entry, code(line).split(" = ", 1)[-1]):
            continue
        body[load] = line
        del body[number]
        del body[at]
        start = at


# parameters

def number_of(text):
    return int(text.rstrip("u"), 0)


def pages(function):
    """The locals that hold one number (or copies of each other that do), read only as a page (<< 8), copied or passed
    on: the number in those places."""
    names = function.locals()
    for name in names:
        group, todo, numbers, fine = {name}, [name], set(), True
        while todo:
            each = todo.pop()
            for line in function.body:
                put = assigned(line)
                if put and put[0] == each:
                    if put[1] == "=" and NUMBER.match(put[2]):
                        numbers.add(put[2])
                    elif put[1] == "=" and put[2] in names:
                        if put[2] not in group:
                            group.add(put[2])
                            todo.append(put[2])
                    else:
                        fine = False
                elif put and put[1] == "=" and put[2] == each and put[0] in names:
                    if put[0] not in group:
                        group.add(put[0])
                        todo.append(put[0])
                elif mentions(each, code(line)):
                    rest = re.sub(rf"\(uint32_t\){each} << 8|(?<=[(,] ){each}(?=[,)])|(?<=\(){each}(?=[,)])", "",
                                  code(line))
                    if mentions(each, rest) or not re.search(r"\w\(|<< 8", code(line)):
                        fine = False
        if not fine or len(numbers) != 1:
            continue
        value = numbers.pop()
        # (a page's number, or the address of one: other numbers in locals are the program's own)
        paged = any(f"(uint32_t){each} << 8" in line for each in group for line in function.body)
        if not paged and not (number_of(value) >= 0x8000 and not number_of(value) & 0xFF):
            continue
        # (the number is there before anything reads it: what reads it is in the block of its first line)
        mentioned = [n for n, line in enumerate(function.body) if any(mentions(each, code(line)) for each in group)]
        put = assigned(function.body[mentioned[0]]) if mentioned else None
        if not put or put[2] != value or mentioned[-1] >= region(function.body, mentioned[0]):
            continue
        kept = []
        for line in function.body:
            put = assigned(line)
            if put and put[0] in group:
                continue
            for each in group:
                line = line.replace(f"(uint32_t){each} << 8", f"0x{number_of(value) << 8:04X}u")
                line = re.sub(rf"(?<![\w.>]){each}\b", value, line)
            line = re.sub(r"\(uint16_t\)\((0x[0-9A-F]{4}u) \| (\w+)\)", r"(uint16_t)(\1 | \2)", line)
            line = re.sub(r"\((0x[0-9A-F]{4}u)\) \| ", r"\1 | ", line)
            kept.append(line)
        function.body = kept
        for each in group:
            function.drop(each)
        return True
    return False


def parameter_name(param):
    return re.search(r"(\w+)$", param)[1]


def all_calls(functions, name):
    for caller in functions.values():
        for number, line in enumerate(caller.body):
            for start, end, given in calls(code(line), name):
                yield caller, number, given


def remove_parameter(functions, function, place, changes):
    del function.params[place]
    changes[function.name] = list(function.params)
    for caller in functions.values():
        for number, line in enumerate(caller.body):
            for start, end, given in calls(line, function.name):
                if not only_reads(given[place]):
                    raise SystemExit(f"sound_rules: {function.name}: a parameter's value does something")
                left = given[:place] + given[place + 1:]
                line = line[:start] + f"{function.name}({', '.join(left)})" + line[end:]
            caller.body[number] = line


def unread(functions):
    """{(function, place)} of the parameters by value nothing reads, but to pass them to another such."""
    where = {function.name: function for function in functions.values()}
    candidates = {(function.name, place) for function in functions.values()
                  for place, param in enumerate(function.params) if not parameter_name(param).startswith("p_")}
    while True:
        dropped = set()
        for name, place in candidates:
            function = where[name]
            variable = parameter_name(function.params[place])
            for line in function.body:
                text = code(line)
                if not mentions(variable, text):
                    continue
                passed = 0
                for other in where:
                    for start, end, given in calls(text, other):
                        passed += sum(1 for n, each in enumerate(given)
                                      if each == variable and (other, n) in candidates)
                if passed != len(re.findall(rf"(?<![\w.>]){variable}\b", text)):
                    dropped.add((name, place))
                    break
        if not dropped:
            return candidates
        candidates -= dropped


def settle(function):
    """An "if" whose condition is numbers alone: what it always does."""
    number = 0
    while number < len(function.body):
        found = re.match(r"if \((0x[0-9A-Fa-f]+|\d+)u >> 8 (==|!=) (0x[0-9A-Fa-f]+|\d+)u\)$",
                         code(function.body[number]))
        if not found:
            number += 1
            continue
        body = function.body

        def block(at):
            level = indent(body[at])
            end = next(n for n in range(at + 1, len(body)) if indent(body[n]) == level and code(body[n]) == "}")
            return end

        first_end = block(number + 1)
        taken = body[number + 2:first_end]
        other, end = [], first_end + 1
        if end < len(body) and code(body[end]) == "else":
            end = block(end + 1) + 1
            other = body[first_end + 3:end - 1]
        true = (number_of(found[1]) >> 8 == number_of(found[3])) == (found[2] == "==")
        body[number:end] = [line[1:] for line in (taken if true else other)]


def parameters(texts, names, renames):
    functions = read_all(texts)
    changes = {}
    for function in functions.values():
        while pages(function):
            pass
    # a parameter every caller gives a place on the same page: the page is written where the function uses it
    for function in functions.values():
        for place, param in enumerate(function.params):
            variable, found = parameter_name(param), set()
            if not param.startswith("uint16_t ") or variable.startswith("p_") \
                    or any(assigned(line) and assigned(line)[0] == variable for line in function.body):
                continue
            for caller, _, given in all_calls(functions, function.name):
                sets = [assigned(each) for each in caller.body if assigned(each) and assigned(each)[0] == given[place]]
                value = sets[0][2] if len(sets) == 1 else given[place]
                page = re.match(r"(0x[0-9A-F]{2}00u)(?: \| sound->\w+)?$", value)
                found.add(page[1] if page else None)
            if len(found) == 1 and None not in found:
                page = found.pop()
                function.body = [re.sub(rf"IN_PAGE\({variable}, ", f"IN_PAGE({page}, ", line) for line in function.body]
    # one read only as its low byte is a byte; the callers give the byte
    for function in functions.values():
        for place, param in enumerate(function.params):
            variable = parameter_name(param)
            if not param.startswith("uint16_t ") or variable.startswith("p_"):
                continue
            body = "\n".join(map(code, function.body))
            reads = len(re.findall(rf"(?<![\w.>]){variable}\b", body))
            whole = re.findall(rf"^(\w+) = {variable};$", body, flags=re.M)
            bytes_ = [each for each in whole if re.search(rf"\buint8_t\b[^;]*\b{each} = ", function.declarations)]
            if not reads or reads != body.count(f"(uint8_t){variable}") + len(bytes_):
                continue
            new = renames.get(f"{function.name}.{variable}", variable)
            function.params[place] = f"uint8_t {new}"
            function.body = [re.sub(rf"\(uint8_t\){variable}\b", new, line) for line in function.body]
            changes[function.name] = list(function.params)
            for caller in functions.values():
                for number, line in enumerate(caller.body):
                    for start, end, given in calls(line, function.name):
                        value = given[place]
                        sets = [assigned(each) for each in caller.body if assigned(each) and assigned(each)[0] == value]
                        found = len(sets) == 1 and re.match(r"0x[0-9A-F]+00u \| (sound->\w+)$", sets[0][2])
                        given[place] = found[1] if found else f"(uint8_t){value}"
                        caller.body[number] = line[:start] + f"{function.name}({', '.join(given)})" + line[end:]
    # a parameter every caller gives the same number
    for function in functions.values():
        for place in range(len(function.params) - 1, -1, -1):
            variable = parameter_name(function.params[place])
            given = {arguments_[place] for _, _, arguments_ in all_calls(functions, function.name)}
            if len(given) != 1 or not NUMBER.match(next(iter(given))) or variable.startswith("p_") \
                    or any(assigned(line) and assigned(line)[0] == variable for line in function.body) \
                    or not any(mentions(variable, code(line)) for line in function.body):
                continue
            value = next(iter(given))
            # (only where it settles something: a number that is a choice of the program's stays a parameter)
            if not any(re.match(rf"if \({variable} >> 8 [!=]= \w+\)$", code(line)) for line in function.body):
                continue
            function.body = [re.sub(rf"(?<![\w.>]){variable}\b", value, line) for line in function.body]
            remove_parameter(functions, function, place, changes)
            settle(function)
    # the ones nothing reads
    gone = unread(functions)
    for function in functions.values():
        for place in range(len(function.params) - 1, -1, -1):
            if (function.name, place) in gone:
                remove_parameter(functions, function, place, changes)
    write_all(texts, functions)
    return changes


def header(text, changes):
    """sound.h's prototypes with the parameters 'changes' says."""
    for name, params in changes.items():
        text, count = re.subn(rf"^((?!\t)[^\n(]*\b{name}\()[^\n]*\);$", lambda f: f[1] + (", ".join(params) or "void")
                              + ");", text, flags=re.M)
        if count > 1:
            raise SystemExit(f"sound_rules: {name} has {count} prototypes")
    return text


def tidy(body):
    """The body without the braces and the "else"s what was taken out left empty."""
    at = 0
    while at + 1 < len(body):
        if body[at].strip() == "{" and body[at + 1].strip() == "}":
            above = body[at - 1].strip() if at else ""
            if above != "else":
                raise SystemExit(f"sound_rules: nothing is left under: {above}")
            del body[at - 1:at + 2]
            at = 0
            continue
        at += 1


def locals(texts):    # (shadows the builtin in this module alone, which does not use it)
    functions = read_all(texts)
    for function in functions.values():
        again = True
        while again:
            again = False
            for name in function.locals():
                puts, read = [], False
                for number, line in enumerate(function.body):
                    text = code(line)
                    if not mentions(name, text):
                        continue
                    put = assigned(line)
                    if put and put[0] == name and only_reads(put[2]):
                        puts.append(number)
                    else:
                        read = True
                        break
                if read:
                    continue
                for number in reversed(puts):
                    del function.body[number]
                function.drop(name)
                again = True
        tidy(function.body)
    write_all(texts, functions)
