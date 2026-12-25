"""
Name:        c_signs.py
Description: over the written C: a member or a local declared with the sign its reads do not want takes the other
             one, where that leaves fewer casts (memory.C_SIGNS; off by default)
Version:     0.1.0
Created:     22-12-2026
Modified:    22-12-2026
Author:      Sebastian Toyos

Only the sign changes, never the width, so every write stores the same bits. Every read of the retyped name is
first given a cast to the type it had, which leaves each value as it was; then c_widths takes out the casts it
proves to change nothing. The change is kept only where the casts left are fewer than before. A member is taken
by its name: every declaration of it flips. Left alone: a name whose address is taken, that a macro, the
runtime or a kept file names, that a line not understood names, whose written value is used, and (for the
operators whose result depends on the sign of what is stored: >>= /= %=, and any step of a 32-bit value
becoming signed) a name written by them.
"""
import collections
import re
from pathlib import Path

from decompiler import c_widths as cw

CAST = re.compile(r"\((?:u?int\d+_t)\)")
DECLARATION = r"(?m)^([ \t]+)(u?int(?:8|16|32)_t)( {name}(?:\[[^\]\n]*\])*;)"


def spelled(kind):
    return f"{'' if kind[2] else 'u'}int{kind[1]}_t"


def flipped(word):
    return word[1:] if word.startswith("u") else "u" + word


def words(text):
    return set(re.findall(r"[A-Za-z_]\w*", text))


def code_of(text):
    return re.sub(r"/\*.*?\*/|//[^\n]*", lambda match: "\n" * match.group().count("\n") or " ", text, flags=re.S)


class Refused(Exception):
    pass


class Sources:
    def __init__(self, out_dir, include_dirs, keep, apart):
        self.out_dir = Path(out_dir)
        self.outside = sorted(path for directory in include_dirs for path in Path(directory).rglob("*.h"))
        self.headers = sorted(self.out_dir.glob("*.h"))
        paths = [path for path in sorted(self.out_dir.rglob("*.c")) if "sound" not in path.parts]
        raw = {path: path.read_bytes().decode("ascii") for path in paths + self.headers}
        self.newline = {path: "\r\n" if "\r\n" in text else "\n" for path, text in raw.items()}
        self.texts = {path: text.replace("\r\n", "\n") for path, text in raw.items()}
        ends = lambda path, names: any(path.relative_to(self.out_dir).as_posix().endswith(end) for end in names)
        self.sources = [path for path in paths if not ends(path, keep)]
        self.kept = [path for path in paths if ends(path, keep)]
        self.apart = {path for path in self.sources if ends(path, apart)}    # (their casts are not counted)
        # what the runtime's C and headers name as a member, and every name of a file left as it is
        self.fixed = set()
        for directory in include_dirs:
            for path in Path(directory).parent.rglob("*.[ch]"):
                code = code_of(path.read_text(encoding="utf-8", errors="replace"))
                for line in code.split("\n"):    # (the runtime reaches the state only through 'game')
                    if re.search(r"\bgame->", line):
                        self.fixed.update(re.findall(r"(?:->|\.)\s*([A-Za-z_]\w*)", line))
        for path in self.kept:
            self.fixed.update(re.findall(r"(?:->|\.)\s*([A-Za-z_]\w*)", code_of(self.texts[path])))
        self.read_types()

    def read_types(self):
        self.types = cw.Types()
        texts = [path.read_text(encoding="utf-8", errors="replace") for path in self.outside]
        texts += [self.texts[path] for path in self.headers]
        for _ in range(2):
            for text in texts:
                self.types.read_file(text)

    def functions(self, path, mention):
        """[(Function, first, end)] of the functions of a file that 'mention' matches."""
        lines = self.texts[path].split("\n")
        found = []
        for name, head, first, end in cw.functions_of(lines):
            if not mention.search("\n".join(lines[first:end])):
                continue
            try:
                tokens = cw.tokens_of(lines[head])
                start = next(i for i, token in enumerate(tokens) if token[1] == "(")
                parameters, _ = self.types.read_parameters(tokens, start + 1)
            except (SyntaxError, IndexError, StopIteration):
                continue
            result = self.types.functions.get(name, (None,))[0]
            found.append((cw.Function(self.types, name, result, parameters, lines[first:end]), first, end))
        return lines, found


def reads(function, number, name, member, new_bits_of):
    """The places of line 'number' where the member (or local) 'name' is read, with the type each has."""
    found = []
    evaluation = cw.Evaluation(function.types, function.scope, set())

    def matches(node):
        if member:
            return node.kind == "member" and node.value[1] == name
        return node.kind == "name" and node.value == name

    def target_of(node):
        node = cw.bare(node)
        while node.kind == "index":
            node = cw.bare(node.args[0])
        return node

    def written(target, operator, parent):
        if parent is not None:
            raise Refused("its written value is used")
        kind = evaluation.visit(target).old
        if not kind or kind[0] != "i":
            raise Refused("not an integer")
        if operator in (">>=", "/=", "%=") or operator == "<<=" and not kind[2]:
            raise Refused(f"written by {operator}")
        if operator != "=" and kind[1] == 32 and not kind[2]:
            raise Refused("a 32-bit step that would become signed")

    def walk(node, parent):
        if node.kind == "unary" and node.value == "&":
            if any(matches(below) for below in node.walk()):
                raise Refused("its address is taken")
        if node.kind == "assign" or node.kind == "post" or (node.kind == "unary" and node.value in ("++", "--")):
            target = target_of(node.args[0])
            if matches(target):
                operator = node.value if node.kind == "assign" else "++"
                written(cw.bare(node.args[0]), operator, parent)
                for below in target.args:
                    walk(below, node)
                inner = cw.bare(node.args[0])
                while inner.kind == "index":
                    walk(inner.args[1], node)
                    inner = cw.bare(inner.args[0])
                for value in node.args[1:]:
                    walk(value, node)
                return
        if node.kind == "index" and matches(target_of(node)):
            kind = evaluation.visit(node).old
            if not kind or kind[0] != "i":
                raise Refused("not an integer")
            found.append((node.start, kind))
            inner = node
            while inner.kind == "index":
                walk(inner.args[1], node)
                inner = cw.bare(inner.args[0])
            for below in inner.args:
                walk(below, inner)
            return
        if matches(node):
            kind = evaluation.visit(node).old
            if not kind or kind[0] != "i":
                raise Refused("not an integer")
            found.append((node.start, kind))
        for arg in node.args:
            walk(arg, node)

    for root, _ in function.statements[number].roots:
        walk(root, None)
    return found


def count(line):
    return len(CAST.findall(line))


def settle(function, numbers):
    """c_widths' removal on the lines 'numbers'."""
    for number in numbers:
        function.reparse(number)
    function.finish()


def try_member(sources, name, index):
    """(gain, {path: text}) of flipping the member 'name', or a Refused."""
    if name in sources.fixed:
        raise Refused("named by the runtime or a kept file")
    new_texts, gain = {}, 0
    declaration = re.compile(DECLARATION.format(name=name))
    declarations, types = 0, set()
    for path in sources.headers:
        types.update(match[1] for match in re.finditer(rf"(?m)^[ \t]+(u?int(?:8|16|32)_t) {name}[\[;]",
                                                       sources.texts[path]))
    access = re.compile(rf"(?<![\w.>)])(?:\(\w+\)|\b\w+)(?:(?:->|\.)\w+)*?(?:->|\.){name}\b")
    for path in sources.headers:
        lines = sources.texts[path].split("\n")
        made = changed = 0
        for number, line in enumerate(lines):
            if not re.search(rf"\b{name}\b", line):
                continue
            if declaration.match(line):
                lines[number] = declaration.sub(lambda match: match[1] + flipped(match[2]) + match[3], line)
                made += 1
                continue
            code = re.sub(r"/\*.*?\*/|//.*", "", line)
            if re.match(r"\s*(/\*|\*)", line) or not re.search(rf"\b{name}\b", code) \
                    or code.startswith("_Static_assert") or re.match(r"[A-Za-z_].*\(.*\);\s*$", code):
                continue    # (a comment, an offset's assert, a prototype's parameter)
            if not re.search(rf"(?:->|\.){name}\b", code):
                if code.lstrip().startswith("#"):    # (a macro's parameter or a name of its own)
                    continue
                raise Refused("a header line not understood")
            found = list(access.finditer(line))
            if len(found) != len(re.findall(rf"(?:->|\.){name}\b", code)) or len(types) != 1:
                raise Refused("a header reads it in a form not understood")
            for match in reversed(found):
                if re.match(r"\s*(?:(?:<<|>>|[-+*/%&|^])?=(?!=)|\+\+|--|\[)", line[match.end():]) \
                        or re.search(r"(?<!&)&\s*$", line[:match.start()]):
                    raise Refused("a header writes it")
                line = line[:match.start()] + f"({next(iter(types))})" + line[match.start():]
                changed += 1
            lines[number] = line
        if made or changed:
            new_texts[path] = "\n".join(lines)
            declarations += made
            gain -= changed
    if not declarations:
        raise Refused("no declaration")
    mention = re.compile(rf"(?:->|\.){name}\b")
    for path in index.get(name, ()):
        lines, functions = sources.functions(path, mention)
        seen = set()
        for function, first, end in functions:
            body = function.lines
            touched = []
            for number, line in enumerate(body):
                if not mention.search(line):
                    continue
                seen.add(first + number)
                if number not in function.statements:
                    raise Refused("a line not understood names it")
                places = reads(function, number, name, True, None)
                before = count(line)
                for start, kind in sorted(places, reverse=True):
                    line = line[:start] + f"({spelled(kind)})" + line[start:]
                body[number] = line
                touched.append((number, before))
            if touched:
                # the types as they will be, for the removal
                saved = [(function.types.structs[struct], old) for struct, old in retype(function.types, name)]
                try:
                    settle(function, [number for number, _ in touched])
                finally:
                    restore(saved, name)
                if path not in sources.apart:
                    gain += sum(before - count(body[number]) for number, before in touched)
                lines[first:end] = body
        for number, line in enumerate(code_of(sources.texts[path]).split("\n")):
            if number not in seen and mention.search(line):
                raise Refused("named outside the functions read")
        new_texts[path] = "\n".join(lines)
    return gain, new_texts


def retype(types, name):
    """Flips the member 'name' in every struct of 'types'; [(struct, its old type)]."""
    def other(kind):
        if kind[0] == "a":
            return ("a", other(kind[1]))
        return cw.integer(kind[1], not kind[2]) if kind[0] == "i" else kind
    changed = []
    for struct, members in types.structs.items():
        if members.get(name):
            changed.append((struct, members[name]))
            members[name] = other(members[name])
    return changed


def restore(saved, name):
    for members, old in saved:
        members[name] = old


def locals_pass(sources, counts):
    """The locals: the same, a function at a time."""
    for path in sources.sources:
        if path in sources.apart:
            continue
        lines = sources.texts[path].split("\n")
        heads = [(name, head, first, end) for name, head, first, end in cw.functions_of(lines)]
        for _, head, first, end in reversed(heads):
            body = lines[first:end]
            tokens = cw.tokens_of(lines[head])
            start = next(i for i, token in enumerate(tokens) if token[1] == "(")
            parameters, _ = sources.types.read_parameters(tokens, start + 1)
            name_of = re.search(r"(\w+)\(", lines[head])[1]
            result = sources.types.functions.get(name_of, (None,))[0]
            tried = set()
            while True:
                function = cw.Function(sources.types, name_of, result, parameters, body)
                candidates = collections.Counter()
                for name, (number, _) in function.declared.items():
                    kind = function.scope.get(name)
                    if name in tried or name in function.fixed or not kind or kind[0] != "i" or kind[1] == 1:
                        continue
                    candidates[name] = sum(count(body[each]) for each in function.uses.get(name, ()))
                candidates = [name for name, weight in candidates.most_common() if weight]
                if not candidates:
                    break
                name = candidates[0]
                tried.add(name)
                try:
                    changed = try_local(function, name, body)
                except Refused:
                    continue
                if changed is not None:
                    body = changed
                    counts["locals"] += 1
            lines[first:end] = body
        sources.texts[path] = "\n".join(lines)


def try_local(function, name, body):
    kind = function.scope[name]
    number_declared = function.declared[name][0]
    mention = re.compile(rf"(?<![\w.>]){name}\b")
    work = list(body)
    function.lines = work
    touched = []
    for number, line in enumerate(body):
        if not mention.search(re.sub(r"/\*.*?\*/", "", line)):
            continue
        if number not in function.statements:
            if number == number_declared:
                continue
            raise Refused("a line not understood names it")
        places = reads(function, number, name, False, None)
        for start, old in sorted(places, reverse=True):
            line = line[:start] + f"({spelled(old)})" + line[start:]
        work[number] = line
        touched.append(number)
    function.scope[name] = cw.integer(kind[1], not kind[2])
    settle(function, touched)
    function.scope[name] = kind
    if sum(count(body[number]) - count(work[number]) for number in touched) <= 0:
        return None
    cw.redeclare(work, {name: (number_declared, spelled(kind), flipped(spelled(kind)))})
    return work


def rewrite(out_dir, include_dirs, keep=(), apart=()):
    """Rewrites the .c and .h files under 'out_dir'. 'keep' are files (their ends) left as they are, 'apart'
    those whose casts are not counted."""
    sources = Sources(out_dir, include_dirs, keep, apart)
    before = dict(sources.texts)
    counts = collections.Counter({"members": 0, "locals": 0})
    refused = {}
    for _ in range(2):
        weight, index = collections.Counter(), collections.defaultdict(list)
        for path in sources.sources:
            code = code_of(sources.texts[path])
            for line in code.split("\n"):
                names = re.findall(r"(?:->|\.)([A-Za-z_]\w*)", line)
                for name in set(names):
                    if path not in index[name]:
                        index[name].append(path)
                    if path not in sources.apart:
                        weight[name] += count(line)
        for name, found in sorted(weight.items(), key=lambda item: (-item[1], item[0])):
            if not found:
                continue
            try:
                gain, texts = try_member(sources, name, index)
            except Refused as why:
                refused[name] = (found, str(why))
                continue
            if gain > 0:
                sources.texts.update(texts)
                sources.read_types()
                counts["members"] += 1
                counts["casts by members"] += gain
                print(f"signs:      member {name} {gain}")
    locals_pass(sources, counts)
    for path, text in sources.texts.items():
        if text != before[path]:
            path.write_bytes(text.replace("\n", sources.newline[path]).encode("ascii"))
    for name, (found, why) in sorted(refused.items(), key=lambda item: -item[1][0])[:30]:
        print(f"signs:      left {name} ({found} casts on its lines): {why}")
    return dict(counts)


if __name__ == "__main__":    # c_signs.py DIR INCLUDE_DIR...: DIR rewritten in place
    import sys
    print(rewrite(sys.argv[1], sys.argv[2:], keep=("system/coins.c", "board_memory_tests.c"), apart=("projection.c",)))
