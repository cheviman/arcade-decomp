"""The allocators' calls in the form C says them in, over the finished C of all the functions.

The original hands an allocator the register it wants the object in, and with no free object leaves it as it was:

  a caller that tests     object = allocate_object(); if (object != NULL)
  one that does not       object = allocate_object_or(object);    with none free, the one it had
  one with no earlier     object = allocate_object_or(no_object); a spare object nothing updates or draws

before() writes the callers that do not test (and result_params.py reads them as calls like any other); tested()
those that do, once result_params.py has said what is read; define() puts the allocators' new definitions in place."""
import re

from . import object_types, result_params

# name -> where its arguments are (count, stack, object) and how the count reads before the call
CALL = re.compile(r"^(\t+)(allocate_object|allocate_object_2|allocate_object_outside_loop|take_free_object)"
                  r"(_results)?\((.*)\);$")
COUNTS = {"allocate_object": "(uint16_t)game->free_object_stack[0]",
          "take_free_object": "(uint16_t)game->free_object_stack[0]",
          "allocate_object_outside_loop": "(uint16_t)game->free_object_stack[0]",
          "allocate_object_2": "(uint16_t)game->free_object_stack_2[0]"}
STACK = "free_object_stack_2_ADDRESS"
OWN = ("allocate_object", "take_free_object")    # (the allocators' own names start so)


def functions_of(text):
    """(name, parameters, first line, last line) of each function of a text."""
    lines, found, at = text.split("\n"), [], 0
    while at < len(lines):
        head = re.match(r"^(?:static )?\w[\w \*]*?\b(\w+)\((.*)\)$", lines[at])
        if head and at + 1 < len(lines) and lines[at + 1] == "{":
            end = next(index for index in range(at + 2, len(lines)) if lines[index] == "}")
            found.append((head.group(1), head.group(2), at, end))
            at = end
        at += 1
    return lines, found


def site(lines, index):
    """The call of an allocator on a line, with the block that receives its object: a dict, or None."""
    match = CALL.match(lines[index])
    if not match:
        return None
    tab, name, _, arguments = match.groups()
    arguments = [each.strip() for each in arguments.split(",")]
    found = {"name": name, "count": arguments[0], "object": arguments[-1], "tab": tab, "start": index,
             "end": index + 1, "stack": arguments[1] if len(arguments) == 3 else None, "made": None}
    made = found["object"].lstrip("&")
    if made.startswith("made_"):    # "{ unwritten; made = &unwritten; call; if (made != &unwritten) x = ...; }"
        kept = re.match(r"^\t+(\*?\w+) = (address_of\()?%s\)?;$" % made, lines[index + 2])
        # (two lines of declarations before the call as result_params reads them, one as it writes them)
        opens = next((index - up for up in (3, 2) if lines[index - up] == tab[:-1] + "{"), None)
        if not kept or opens is None or lines[index + 3] != tab[:-1] + "}":
            raise SystemExit(f"ALLOCATIONS: a block not as expected at {lines[index]}")
        found.update(start=opens, end=index + 4, tab=tab[:-1], made=made,
                     target=kept.group(1), number=bool(kept.group(2)))
    else:    # the object's own variable is handed over
        target = found["object"][1:] if found["object"].startswith("&") else "*" + found["object"]
        found.update(target=target, number=False)    # (the allocator takes an object's variable)
    return found


def variable(count):
    """A count's argument as the C reads it: "&x" is x, "p_x" is *p_x."""
    return count[1:] if count.startswith("&") else "*" + count


def read_after(lines, last, start, argument, skip):
    """Whether what a call leaves in an argument's place is read after it (as far as it is written again)."""
    name = variable(argument)
    if name.startswith("*"):
        return True
    for line in lines[start:last]:
        if skip and re.match(r"\s*if \(.*\b%s\b" % name, line):
            skip = False
            continue
        if re.search(r"&%s\b" % name, line) or re.match(r"\s*%s = " % name, line):
            return False
        if re.search(r"(?<![\w.>])%s\b" % name, line) and not re.match(r"\s*u?int\d+_t ", line):
            return True
    return False


def tests_count(lines, found):
    argument = variable(found["count"]).lstrip("*")
    return bool(re.match(r"\s*if \(.*\b%s\b" % argument, lines[found["end"]]))


def never_written(lines, first, parameters, found):
    """Whether nothing wrote the caller's variable before this call: a local, no loop round the call."""
    name = found["target"]
    if name.startswith("*") or re.search(r"\b%s\b" % name, parameters):
        return False
    depth = len(found["tab"])
    for line in reversed(lines[first:found["start"]]):
        if re.search(r"(?<![\w.>])%s = (?!NULL[;,]|0u?[;,])|&%s\b|\b%s = (?!NULL\b|0u?\b)" % (name, name, name), line):
            return False
        inner = len(line) - len(line.lstrip("\t"))
        if line.strip() and inner < depth and line.strip() not in ("{", "}"):
            depth = inner
            if re.match(r"(do|for|while)\b", line.strip()):
                return False
    return True


def before(texts, header, spare_sites):
    """The calls of the allocators that do not test the count, written with allocate_object..._or(). 'spare_sites':
    (function, variable) whose first such call gets no_object, the variable holding no object (a number's place).
    Returns the texts to give result_params.py besides (the _or functions), the header and the report."""
    report, names, done = [], set(), set()
    for key, text in list(texts.items()):
        lines, functions = functions_of(text)
        edits, numbers = [], []
        for name, parameters, first, last in functions:
            if name.startswith(OWN) and name != "allocate_object_or_start_list":
                continue
            for index in range(first, last):
                found = site(lines, index)
                if found is None or tests_count(lines, found):
                    continue
                target, tab = found["target"], found["tab"]
                spare = (name, target) in spare_sites and (name, target) not in done
                if spare:
                    done.add((name, target))
                elif never_written(lines, first, parameters, found):
                    spare = True
                number = found["number"]
                given = "no_object" if spare else f"pointer_if_any({target})" if number else target
                call = f"{found['name']}_or({given})"
                new = []
                if read_after(lines, last, found["end"], found["count"], False):
                    new.append(f"{tab}{variable(found['count'])} = {COUNTS[found['name']]};")
                if found["stack"] and read_after(lines, last, found["end"], found["stack"], False):
                    new.append(f"{tab}{variable(found['stack'])} = {STACK};")
                new.append(f"{tab}{target} = address_of({call});" if number else f"{tab}{target} = {call};")
                edits.append((found["start"], found["end"], new))
                if number:
                    numbers.append((name, target))
                names.add(found["name"])
                report.append((name, target, "no_object" if spare else "the one it had", found["name"]))
        for start, end, new in sorted(edits, reverse=True):
            lines[start:end] = new
        # a number that gets no_object's address, 0, is read as a pointer by OBJECT() (a throwaway copy, what the
        # original's writes to the program ROM come to), not by pointer_if_any() (NULL, which stops the program)
        for name, variable_name in {(name, found) for name, found in numbers}:
            for first, last in [(first, last) for each, _, first, last in functions_of("\n".join(lines))[1]
                                if each == name]:
                for index in range(first, last):
                    lines[index] = re.sub(r"(?<!_or\()\bpointer_if_any\(%s\)" % re.escape(variable_name),
                                          lambda match: f"OBJECT({variable_name})", lines[index])
        if edits:
            texts[key] = "\n".join(lines)
    missed = set(spare_sites) - done
    if missed:
        raise SystemExit(f"ALLOCATION_SPARE: no such call: {sorted(missed)}")
    extra, prototypes = {}, []
    for name in sorted(names):
        parameters = "uint32_t *p_free_count, uint32_t *p_free_stack" if name == "allocate_object_2" else None
        stack = ", &free_stack" if parameters else ""
        extra["or", name] = "\n".join((
            f"struct object *{name}_or(struct object *otherwise)", "{",
            f"\tuint32_t free_count = 0{', free_stack = 0' if parameters else ''};",
            "\tstruct object *object = NULL;", "",
            f"\t{name}(&free_count{stack}, &object);",
            "\tif (free_count != 0u)", "\t\treturn object;", "\treturn otherwise;", "}", ""))
        prototypes.append(f"struct object *{name}_or(struct object *otherwise);")
    at = header.rindex("#endif")
    header = header[:at] + "\n".join(prototypes) + "\n\n" + header[at:]
    return extra, header, report


def tested(texts, allocators):
    """The calls that test the count (result_params.py's C): "made = allocate_object(); if (made != NULL) x = made;"
    and the test of 'made'. Returns {(function, made): x} where what x held is read by nobody when none is free."""
    functions, plain = {}, {}
    for key, text in texts.items():
        for match in result_params.Function.HEADER.finditer(text):
            end = text.find("\n}\n", match.start())
            end = len(text) if end < 0 else end + 3
            function = result_params.Function(key, text[match.start():end], next(
                result_params.Function.HEADER.finditer(text[match.start():end])))
            functions[function.name] = function
    program = result_params.Program(functions, (), {name + "_results" if name + "_results" in functions else name: at
                                                   for name, at in allocators.items()})
    program.solve()
    dead, count = {}, 0
    for key, text in list(texts.items()):
        lines, found_functions = functions_of(text)
        changed = False
        for name, parameters, first, last in reversed(found_functions):
            if name.startswith(OWN) and name != "allocate_object_or_start_list":
                continue
            made_here, index = [], first
            while index < last:
                found = site(lines, index) if CALL.match(lines[index]) else None
                if found is None:
                    index += 1
                    continue
                if not tests_count(lines, found):
                    raise SystemExit(f"ALLOCATIONS: {name} still calls {found['name']} without a test")
                target, tab = found["target"], found["tab"]
                made = "made_" + re.sub(r"^\*?(?:p_)?", "", target)
                if made not in made_here:
                    made_here.append(made)
                test = lines[found["end"]]
                passed = not found["count"].startswith("&")    # (the count goes back to the caller's caller)
                new = []
                if passed:
                    new.append(f"{tab}{variable(found['count'])} = {COUNTS[found['name']]};")
                if found["stack"] and read_after(lines, last, found["end"], found["stack"], False):
                    new.append(f"{tab}{variable(found['stack'])} = {STACK};")
                new.append(f"{tab}{made} = {found['name']}();")
                new.append(f"{tab}if ({made} != NULL)")
                new.append(f"{tab}\t{target} = address_of({made});" if found["number"] else f"{tab}\t{target} = {made};")
                if not passed:
                    argument = variable(found["count"])
                    test, replaced = re.subn(r"(?:\(uint8_t\))?(?<![\w*])%s (==|!=) 0u" % re.escape(argument),
                                             lambda m: f"{made} {m.group(1)} NULL", test, count=1)
                    if not replaced:
                        raise SystemExit(f"ALLOCATIONS: {name}: a test not as expected: {test.strip()}")
                    if dead_without(program, name, target, count_of=found, lines=lines):
                        dead[name, made, count] = target
                new.append(test)
                lines[found["start"]:found["end"] + 1] = new
                last += len(new) - (found["end"] + 1 - found["start"])
                index = found["start"] + len(new)
                count += 1
                changed = True
            if made_here:
                lines.insert(first + 2, f"\tstruct object *{', *'.join(f'{each} = NULL' for each in made_here)};")
        if changed:
            texts[key] = "\n".join(lines)
    return dead


def dead_without(program, function_name, target, count_of, lines):
    """Whether no path without an object reads what 'target' held before the allocation."""
    function = program.functions[function_name]
    seen = []

    class Watch(result_params.Live):
        def allocated(self, call, test, live, made, then_has_it):
            paths = [self.statement(test.parts[0], set(live)),
                     self.statement(test.parts[1], set(live)) if len(test.parts) > 1 else set(live)]
            without = self.expression(test.tokens, paths[1 if then_has_it else 0])
            seen.append((made, made in without))
            return super().allocated(call, test, live, made, then_has_it)

    Watch(program, function, program.ends(function, program.needed[function_name])).run()
    found = [read for made, read in seen if made == target]
    return bool(found) and not any(found)


def define(texts, header):
    """The allocators' definitions in the form the callers now use, in the places the old ones were."""
    body = {
        "allocate_object": [
            "\tuint16_t free_count = (uint16_t)game->free_object_stack[0];", "\tstruct object *object = NULL;", "",
            "\tif (free_count == 0u)", "\t\treturn NULL;",
            "\tobject = object_from_link((uint16_t)game->free_object_stack[free_count]);",
            "\tgame->free_object_stack[0]--;", "\tlink_object(object);",
            "\treturn object;"],
        "take_free_object": [
            "\tuint16_t free_count = (uint16_t)game->free_object_stack[0];", "\tstruct object *object = NULL;", "",
            "\tif (free_count == 0u)", "\t\treturn NULL;",
            "\tobject = object_from_link((uint16_t)game->free_object_stack[free_count]);",
            "\tgame->free_object_stack[0]--;", "\treturn object;"],
        "allocate_object_2": [
            "\tuint16_t free_count = (uint16_t)game->free_object_stack_2[0];", "\tstruct object *object = NULL;", "",
            "\tif (free_count == 0u)", "\t\treturn NULL;",
            "\tobject = object_from_link((uint16_t)game->free_object_stack_2[free_count]);",
            "\tgame->free_object_stack_2[0]--;", "\treturn object;"],
        "allocate_object_outside_loop": [
            "\tfirst_object = pointer_if_any(game->first_object_address);",
            "\tlast_object = pointer_if_any(game->last_object_address);", "\treturn allocate_object();"],
    }
    used = "\n".join(texts.values())
    placed = set()
    for key, text in list(texts.items()):
        lines, functions = functions_of(text)
        changed = False
        for name, _, first, last in reversed(functions):
            base = re.sub(r"_(results|only)$", "", name)
            if base not in body:
                continue
            new = []
            if base not in placed:
                placed.add(base)
                new = [f"struct object *{base}(void)", "{", *body[base], "}"]
                if f"{base}_or(" in used:
                    new += ["", f"/* The same for a caller that does not look: with none free the original goes on writing "
                            "in the object it had */",
                            f"struct object *{base}_or(struct object *otherwise)", "{",
                            f"\tstruct object *object = {base}();", "",
                            "\tif (object == NULL)", "\t\tobject = otherwise;",
                            "\treturn object != NULL ? object : no_object;", "}"]
            lines[first:last + 1] = new
            changed = True
        if changed:
            texts[key] = "\n".join(lines).rstrip("\n") + "\n"
    if placed != set(body):
        raise SystemExit(f"ALLOCATIONS: no definition of {sorted(set(body) - placed)}")
    for base in body:
        header = re.sub(rf"^[^\n(=]*\b{base}(?:_results|_only)?\([^\n]*\);\n", "", header, flags=re.M)
    at = header.rindex("#endif")
    prototypes = [f"struct object *{base}(void);" for base in body]
    spare = ["/* what an allocation with none free writes in where the original had no object to go on with: nothing",
             "   updates or draws it */", "#define no_object ((struct object *)s32_spare_object)", ""]
    return header[:at] + "\n".join(spare + prototypes) + "\n\n" + header[at:]


def collapse(texts, dead):
    """"made = f(); if (made != NULL) x = made; if (made != NULL)" as "x = f(); if (x != NULL)" where what x held
    is read by nobody without an object, and x is an object's variable; unused "made" declarations go."""
    wanted = {}
    for (function, made, _), target in dead.items():
        wanted.setdefault(function, set()).add((made, target))
    count = 0
    for key, text in list(texts.items()):
        lines, functions = functions_of(text)
        for name, _, first, last in reversed(functions):
            for index in range(last - 3, first, -1):
                match = re.match(r"^(\t+)(made_\w+) = (\w+)\(\);$", lines[index])
                if not match:
                    continue
                tab, made, call = match.groups()
                kept = re.match(r"^\t+(\*?\w+) = %s;$" % made, lines[index + 2])
                if not kept or (made, kept.group(1)) not in wanted.get(name, ()):
                    continue
                target = kept.group(1)
                test = lines[index + 3].replace(f"{made} != NULL", f"{target} != NULL") \
                    .replace(f"{made} == NULL", f"{target} == NULL")
                if made in test:
                    continue
                lines[index:index + 4] = [f"{tab}{target} = {call}();", test]
                count += 1
        text = "\n".join(lines)
        for name, _, first, last in reversed(functions_of(text)[1]):
            lines = text.split("\n")
            body = "\n".join(lines[first:last + 1])
            for made in set(re.findall(r"\b(made_\w+) = NULL", body)):
                if len(re.findall(r"\b%s\b" % made, body)) == 1:
                    body = re.sub(r"\n\tstruct object \*%s = NULL;" % made, "", body)
                    body = re.sub(r"\*%s = NULL, " % made, "", body)
                    body = re.sub(r", \*%s = NULL(?=[,;])" % made, "", body)
            lines[first:last + 1] = body.split("\n")
            text = "\n".join(lines)
        texts[key] = text
    return count


def tidy(texts, leave=None):
    """The locals nothing names any more, out of their declarations. Returns how many."""
    declaration = re.compile(r"^(\t+)((?:const )?(?:struct \w+|u?int\d*_t))\s+(\*{0,2}\w+(?: = [^,;()]+)?"
                             r"(?:, \*{0,2}\w+(?: = [^,;()]+)?)*);$")
    count = 0
    for key, text in list(texts.items()):
        lines, functions = functions_of(text)
        for name, _, first, last in reversed(functions):
            if leave and re.search(leave, name):
                continue
            body = "\n".join(re.sub(r"/\*.*?\*/|//.*", "", each) for each in lines[first:last])
            for index in range(last - 1, first, -1):
                match = declaration.match(lines[index])
                if not match:
                    continue
                tab, kind, items = match.groups()
                items = items.split(", ")
                kept = [each for each in items
                        if len(re.findall(r"(?<![\w.])(?<!->)%s\b" % re.match(r"\**(\w+)", each).group(1), body)) > 1]
                if len(kept) == len(items):
                    continue
                count += len(items) - len(kept)
                if kept:
                    lines[index] = f"{tab}{kind} {', '.join(kept)};"
                    continue
                del lines[index]
                if lines[index] == "" and (lines[index - 1] == "" or lines[index - 1].endswith("{")):
                    del lines[index]
        texts[key] = "\n".join(lines)
    return count


class Hooks:
    """All of this round result_params.py, over the texts of the written C (result_params.rewrite_written)."""

    def __init__(self, settings, ram_h, runtime, reports):
        self.settings, self.ram_h, self.runtime, self.reports = settings, ram_h, runtime, reports
        self.added, self.spared = {}, []

    def before(self, functions, header):
        texts(functions, self.settings.ALLOCATION_BEFORE)
        self.added, header, self.spared = before(functions, header, self.settings.ALLOCATION_SPARE)
        functions.update(self.added)
        return header

    def after(self, functions, header):
        for key in self.added:
            del functions[key]
        allocators = self.settings.RESULT_ALLOCATORS
        dead = tested(functions, allocators)
        header = define(functions, header)
        if self.settings.OBJECT_STRICT:    # (once more, on the finished C: what nothing but objects reaches now)
            taken, comments = [], []

            def aside(match):    # (object_types.py reads code: a comment's brackets are none of it)
                comments.append(match[0])
                return f"@{len(comments) - 1}@"

            # (projection.c is the host's: no function of the game is in it)
            game = {key: re.sub(r"/\*.*?\*/", aside, text, flags=re.S) for key, text in functions.items()
                    if getattr(key[0], "name", None) != "projection.c"}
            outside = "".join(path.read_text(encoding="utf-8", errors="ignore") for path in sorted(self.runtime.rglob("*.c")))
            header, counts, _ = object_types.rewrite(game, header, outside, {}, (), self.settings.OBJECT_UNTYPED,
                                                     self.ram_h.read_text(encoding="ascii"), True, taken)
            for key, text in game.items():
                functions[key] = re.sub(r"@(\d+)@", lambda match: comments[int(match[1])], text)
            (self.reports / "object_types.txt").write_text("".join(
                f"{'typed' if why is None else 'number'}\t{function}\t{name}\t{why or ''}\n"
                for function, name, why in taken), encoding="ascii")
            print("strict:     " + ", ".join(f"{what} {count}" for what, count in sorted(counts.items())))
        print(f"allocations: {len(self.spared)} calls that do not test, {collapse(functions, dead)} tested as one line")
        (self.reports / "allocations.txt").write_text("".join("\t".join(each) + "\n" for each in self.spared),
                                                      encoding="ascii")
        texts(functions, self.settings.ALLOCATION_TEXTS)
        at = header.rindex("#endif")
        return header[:at] + "".join(line + "\n" for line in self.settings.ALLOCATION_DEFINES) + "\n" + header[at:]


def texts(texts_, replacements):
    """The settings' own rewrites, before all of this or of the finished C: (function, the lines as they come out, as they are written)."""
    for function, old, new in replacements:
        found = [key for key, text in texts_.items() if re.search(rf"^[^\n(=]*\b{function}\([^\n]*\)\n\{{", text, re.M)
                 and old in text]
        if len(found) != 1 or texts_[found[0]].count(old) < 1:
            raise SystemExit(f"ALLOCATION_TEXTS: {function} no longer has: {old.strip()[:60]}")
        texts_[found[0]] = texts_[found[0]].replace(old, new)
