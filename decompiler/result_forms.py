"""What result_params.py leaves, in the form a person writes it. Four steps over the final C, two before the
pass and two after it (memory.RESULT_PARAMS):

given_by_caller: a result that is a constant address, or what the function reads from the state before it does
anything else, is taken by the caller itself, before the call.

upper_halves: liveness by halves of a word. "x = (x & 0xFFFF0000u) | y" where nothing reads the upper half of
x after it is "x = y": the upper half that came in is then not read, and result_params.py drops it.

returned: a function left with one result returns it; where what came in is read, it takes it by value
("x = f(x)").

folded: the leftovers of parameters that became locals.
"""
import re
from collections import Counter

from decompiler import result_params as rp

HIGH = "^"      # the upper half of a variable, beside the variable's own name
ALL = frozenset(("uint16_t", "int16_t", "uint8_t", "int8_t", "bool", "char"))
NARROW_CAST = frozenset(("uint16_t", "int16_t", "uint8_t", "int8_t"))
SAFE = frozenset(("|", "&", "^", "+", "-", "*", "~", "(", ")"))
INTEGERS = frozenset(("uint32_t", "int32_t", "uint16_t", "int16_t", "uint8_t", "int8_t"))


def split(texts):
    """{(key, number): text} of each function of the texts, a text with two (a function and its other version)
    cut before the second's comment."""
    pieces = {}
    for key, text in texts.items():
        heads = [match.start() for match in rp.Function.HEADER.finditer(text)]
        cuts = [0]
        for head in heads[1:]:
            before = text[:head].rstrip()
            cuts.append(before.rfind("/*") if before.endswith("*/") else head)
        for number, (first, last) in enumerate(zip(cuts, cuts[1:] + [len(text)])):
            pieces[key, number] = text[first:last]
    return pieces


def join(pieces, texts):
    found = {}
    for (key, _), text in pieces.items():
        found[key] = found.get(key, "") + text
    texts.update(found)


def functions_of(texts):
    """{name: Function} of the texts with one function each, and what the others name (left as it is)."""
    found, named = {}, set()
    for key, text in texts.items():
        matches = list(rp.Function.HEADER.finditer(text))
        if len(matches) != 1:
            named |= set(re.findall(r"\b(\w+)\(", text))
            continue
        function = rp.Function(key, text, matches[0])
        found[function.name] = function
    for name, function in found.items():
        for index, token in enumerate(function.tokens):
            if token.kind == "name" and token.text in found and function.tokens[index + 1].text != "(" \
                    and function.tokens[index - 1].text not in (".", "->") and token.text not in function.locals:
                named.add(token.text)
    return found, named


def solved(functions, facts=()):
    facts = {(name, param) for name, param in facts    # (those of parameters still there)
             if name in functions and param in {each.name for each in functions[name].params}}
    program = rp.Program(functions, facts)
    program.solve()
    return program


def held_by(program, frozen):
    return {callee for caller, _, callee in program.sites if caller in frozen}


def set_prototype(header_text, name, text):
    """'header_text' with the prototype of 'name' as the function 'text' has it now."""
    match = rp.Function.HEADER.search(text)
    line = text[match.start():match.end() - 2] + ";"
    old = re.compile(rf"^[^\n(=]*\b{name}\([^\n]*\);$", re.M)
    header_text, found = old.subn(lambda _: line, header_text, count=1)
    if not found:
        raise SystemExit(f"RESULT_PARAMS: no prototype of {name} in game.h")
    return header_text


# ---- results the caller takes itself ----

READS = re.compile(r"mem_read(?:8|16|32)|" + rp.PURE.pattern)


def givable(program, function, index):
    """The expression the caller can work out for result 'index', or None."""
    param = function.params[index]
    body = function.text[function.match.end():]
    uses = list(re.finditer(rf"(?<![\w.>])(\*?){param.name}\b", body))
    writes = list(re.finditer(rf"(?m)^\t\*{param.name} = ([^;\n]+);$", body))
    if len(writes) != 1 or any(not use[1] for use in uses) \
            or len(re.findall(rf"\*{param.name} (?:[-+*/&|^]|<<|>>)?=(?!=)", body)) != 1 \
            or index not in program.must[function.name] \
            or "*" + param.name in program.entry(function, set()):
        return None
    expression = writes[0][1]
    if re.fullmatch(r"\w+_ADDRESS", expression):
        return expression
    # what it reads from the state before anything else: only results' writes like it above
    above = [line for line in body[:writes[0].start()].split("\n") if line.strip() and line != "{"]
    top = rp.TYPES if hasattr(rp, "TYPES") else ""
    for line in above:
        if re.match(rf"\t(?:const )?(?:{top}) [^\n(]*;$", line):
            continue
        other = re.match(r"\t\*p_\w+ = ([^;]+);$", line)
        if not other or "*p_" in other[1]:
            return None
    tokens = rp.tokens_of(expression)
    for at, token in enumerate(tokens):
        if token.kind != "name" or at and tokens[at - 1].text in (".", "->"):
            continue
        if token.text in function.locals:
            return None
        if at + 1 < len(tokens) and tokens[at + 1].text == "(" and token.text not in rp.TYPE_WORDS \
                and not READS.fullmatch(token.text):
            return None
    return expression


def statement_line(text, at):
    """(start, indent) of the line of the call at 'at', where the call is a statement of its own."""
    start = text.rfind("\n", 0, at) + 1
    end = text.find("\n", at)
    if text[start:at].strip() or not text[start:end].endswith(");"):
        return None
    return start, text[start:at]


def given_by_caller(texts, header_text, fixed, frozen, facts, counts):
    functions, named = functions_of(texts)
    fixed = set(fixed) | named
    program = solved(functions, facts)
    held = held_by(program, frozen)
    sites = {}
    for key, site in program.sites.items():
        sites.setdefault(key[2], []).append((key, site))
    plan_of, lines = {}, {}
    for name, function in functions.items():
        if name in fixed or name in frozen or name in held or name not in sites:
            continue
        for index in function.results:
            expression = givable(program, function, index)
            if expression is None:
                continue
            added = []
            for (caller, at, _), (live, places, arguments) in sites[name]:
                place = places[index]
                line = statement_line(functions[caller].text, at)
                others = {token.text for number, argument in enumerate(arguments) if number != index
                          for token in argument}
                if place is None or line is None or place.lstrip("*") in others \
                        or list(places.values()).count(place) > 1:
                    break
                if index in live:
                    added.append((caller, line, f"{place} = {expression};"))
            else:
                plan_of.setdefault(name, rp.Plan()).gone.add(index)
                for caller, line, assignment in added:
                    lines.setdefault(caller, {}).setdefault(line, []).append(assignment)
                counts["results the caller takes itself"] += 1
    # the lines before the calls, then (the text read anew) the calls lose the arguments
    for name, found in lines.items():
        text = functions[name].text
        for (start, indent), assignments in sorted(found.items(), reverse=True):
            call_end = text.index(";\n", start) + 2
            before = text[:start].rstrip("\n").split("\n")[-1].strip()
            marked = re.search(r"(?m)^\t+\{\n\t+struct object unwritten;\n(?:\t+struct object \*\w+ = &unwritten;\n)+\Z",
                               text[:start])
            if marked:    # (a block that marks "none": the lines go before it)
                above = text[marked.start():start]
                before_indent = above[:above.index("{")]
                text = text[:marked.start()] + "".join(f"{before_indent}{each}\n" for each in assignments) \
                    + text[marked.start():]
                continue
            block = "".join(f"{indent}{each}\n" for each in assignments) + text[start:call_end]
            if re.match(r"(?:if|else if|while|for) \(.*\)$|else$", before):    # (the call was a body of its own)
                block = f"{indent[:-1]}{{\n{block}{indent[:-1]}}}\n"
            text = text[:start] + block + text[call_end:]
        texts[functions[name].key] = text
    functions, _ = functions_of(texts)
    program = solved(functions, facts)
    written = {}
    for name in {caller for caller, _, callee in program.sites if callee in plan_of} | set(plan_of):
        written[name] = rp.rewrite_calls(program, functions[name], plan_of, Counter())
    for name, plan in plan_of.items():
        text = written[name]
        function = rp.Function(functions[name].key, text, rp.Function.HEADER.search(text))
        text = rp.own_locals(text, function, plan, Counter())
        header_text = set_prototype(header_text, name, text)
        written[name] = text
    for name, text in written.items():
        texts[functions[name].key] = rp.tidy(text, functions[name].key, counts)
    return header_text


# ---- upper halves nobody reads ----

class Halves:
    """A backward pass of liveness over a function where a variable of 32 bits is two: its name, and its name
    with HIGH for the upper half."""

    def __init__(self, analysis, function, ends, uses=True):
        self.analysis, self.function, self.ends, self.uses = analysis, function, frozenset(ends), uses
        self.breaks, self.continues, self.cases = [], [], []
        self.types = analysis.types[function.name]

    def wide(self, name):
        return self.types.get(name, "uint32_t") not in ALL

    def run(self):
        return self.statement(self.function.body, set(self.ends))

    def statement(self, statement, live):
        kind = statement.kind
        if kind == "block":
            for part in reversed(statement.parts):
                live = self.statement(part, live)
            return live
        if kind == "simple":
            return self.simple(statement.tokens, live, statement)
        if kind == "return":
            live = set(self.ends)
            return self.evaluate(statement.tokens, live, "R" + HIGH in self.ends)
        if kind == "break":
            return set(self.breaks[-1])
        if kind == "continue":
            return set(self.continues[-1])
        if kind in ("case", "default"):
            self.cases[-1].append((kind, set(live)))
            return live
        if kind == "if":
            then = self.statement(statement.parts[0], set(live))
            other = self.statement(statement.parts[1], set(live)) if len(statement.parts) > 1 else live
            return self.evaluate(statement.tokens, then | other, True)
        if kind == "switch":
            self.breaks.append(set(live))
            self.cases.append([])
            self.statement(statement.parts[0], set(live))
            found, cases = set(), self.cases.pop()
            self.breaks.pop()
            for _, at in cases:
                found |= at
            if not any(case == "default" for case, _ in cases) and not rp.every_value(statement):
                found |= live
            return self.evaluate(statement.tokens, found, True)
        head = set()
        if kind == "for":
            first, test, step = rp.split_top(statement.tokens, ";")
        while True:
            if kind == "while":
                self.breaks.append(set(live))
                self.continues.append(set(head))
                body = self.statement(statement.parts[0], set(head))
                new = self.evaluate(statement.tokens, body | live, True)
            elif kind == "do":
                tested = self.evaluate(statement.tokens, head | live, True)
                self.breaks.append(set(live))
                self.continues.append(set(tested))
                new = self.statement(statement.parts[0], set(tested))
            else:
                again = self.simple(step, set(head), None) if step else set(head)
                self.breaks.append(set(live))
                self.continues.append(set(again))
                body = self.statement(statement.parts[0], set(again))
                new = self.evaluate(test, body | live, True) if test else body
            self.breaks.pop()
            self.continues.pop()
            if new <= head:
                break
            head |= new
        if kind == "for" and first:
            head = self.simple(first, head, None)
        return head

    def variable(self, tokens):
        words = [token.text for token in tokens]
        if len(words) > 2 and words[0] == "(" and words[-1] == ")":
            words = words[1:-1]
        if len(words) == 1 and words[0] in self.function.locals:
            return words[0]
        if len(words) == 2 and words[0] == "*" and words[1] in self.function.by_pointer:
            return "*" + words[1]
        return None

    def partial(self, name, value):
        """The value's other operand where it is "(name & 0xFFFF0000u) | other", else None."""
        parts = rp.split_top(value, "|")
        if len(parts) != 2:
            return None
        kept = "".join(token.text for token in parts[0])
        if kept not in (f"({name}&0xFFFF0000u)", f"({name}&~0xFFFFu)"):
            return None
        return parts[1]

    def simple(self, tokens, live, statement):
        if not tokens:
            return live
        if rp.is_declaration(tokens):
            for part in reversed(rp.split_top(tokens, ",")):
                sides = rp.split_top(part, "=")
                name = rp.declarator(part)
                high = name + HIGH in live
                wanted = high or name in live
                live.discard(name)
                live.discard(name + HIGH)
                if len(sides) > 1 and (wanted or not self.pure(sides[1])):
                    live = self.evaluate(sides[1], live, high and self.wide(name))
            return live
        depth = 0
        for index, token in enumerate(tokens):
            depth += token.text in rp.OPEN
            depth -= token.text in rp.CLOSE
            if depth == 0 and token.text in rp.ASSIGN:
                target, value = tokens[:index], tokens[index + 1:]
                name = self.variable(target)
                if name is None:
                    live = self.evaluate(value, live, True)
                    return self.evaluate(target, live, True)
                low, high = name in live, name + HIGH in live
                if token.text == "=":
                    other = self.partial(name, value) if self.wide(name) else None
                    if other is not None:    # the upper half stays what it was
                        if statement is not None and self.uses:
                            self.analysis.partials.setdefault((self.function.name, statement.start), [statement, False])
                            self.analysis.partials[self.function.name, statement.start][1] |= high
                        live.discard(name)
                        if low or high or not self.pure(other):
                            live = self.evaluate(other, live, high)
                        return live
                    cleared = self.cleared(name, token.text, value)
                    live.discard(name)
                    live.discard(name + HIGH)
                    if low or high or not self.pure(value):
                        live = self.evaluate(value, live, high and self.wide(name))
                    return live
                if self.cleared(name, token.text, value):
                    if statement is not None and self.uses:
                        self.analysis.partials.setdefault((self.function.name, statement.start), [statement, False])
                        self.analysis.partials[self.function.name, statement.start][1] |= high
                    live.discard(name)
                    return live
                if low or high or not self.pure(value):
                    live.add(name)
                    if token.text in (">>=", "/=", "%=") and self.wide(name):
                        live.add(name + HIGH)
                    live = self.evaluate(value, live, high)
                return live
        if len(tokens) > 1 and (tokens[-1].text in ("++", "--") or tokens[0].text in ("++", "--")):
            if self.variable(tokens[:-1] if tokens[-1].text in ("++", "--") else tokens[1:]) is not None:
                return live
        return self.evaluate(tokens, live, True)

    def cleared(self, name, operator, value):
        """Whether "name operator value" only clears the lower half."""
        words = "".join(token.text for token in value)
        return self.wide(name) and (operator == "&=" and words in ("0xFFFF0000u", "~0xFFFFu")
                                    or operator == "=" and words in (f"{name}&0xFFFF0000u", f"{name}&~0xFFFFu"))

    def pure(self, tokens):
        return rp.pure(tokens)

    def evaluate(self, tokens, live, high):
        """'tokens' worked out; 'high': whether the upper half of the result is read."""
        calls, index = [], 0
        while index < len(tokens) - 1:
            token = tokens[index]
            if token.kind == "name" and tokens[index + 1].text == "(" and token.text in self.analysis.functions \
                    and (index == 0 or tokens[index - 1].text not in (".", "->")):
                end = rp.closing(tokens, index + 1)
                calls.append((index, end, token.text))
                index = end + 1
            else:
                index += 1
        inside = set()
        for first, end, _ in calls:
            inside.update(range(first, end + 1))
        self.reads(tokens, inside, live, high)
        for first, end, name in reversed(calls):
            used = not (first == 0 and end == len(tokens) - 1) or high
            live = self.call(name, tokens[first:end + 1], live, high if used else False)
        return live

    def narrow_groups(self, tokens, high):
        """The token numbers whose value only reaches a lower half."""
        def safe(part):
            for at, token in enumerate(part):
                if token.kind in ("name", "number") or token.text in SAFE:
                    continue
                if token.text == "<<" and at + 1 < len(part) and part[at + 1].kind == "number":
                    continue
                return False
            return not any(token.text == "(" and at and part[at - 1].kind == "name"
                           and part[at - 1].text not in rp.TYPE_WORDS for at, token in enumerate(part))
        if not high and safe(tokens):
            return set(range(len(tokens)))
        found = set()
        for at in range(len(tokens) - 3):    # (uint16_t)x, (uint16_t)*p, (uint16_t)(...)
            if tokens[at].text == "(" and tokens[at + 1].text in NARROW_CAST and tokens[at + 2].text == ")" \
                    and (at == 0 or tokens[at - 1].text != "sizeof"):
                start = at + 3
                if tokens[start].text == "(":
                    end = rp.closing(tokens, start)
                    if safe(tokens[start:end + 1]):
                        found.update(range(start, end + 1))
                elif tokens[start].text == "*":
                    found.update((start, start + 1))
                elif start + 1 >= len(tokens) or tokens[start + 1].text not in ("->", ".", "[", "("):
                    found.add(start)
        for at, token in enumerate(tokens):    # x & 0xFFFFu
            if token.text != "&" or at == 0 or at + 1 >= len(tokens) or tokens[at + 1].kind != "number":
                continue
            if int(tokens[at + 1].text.rstrip("uUlL"), 0) > 0xFFFF:
                continue
            first = at - 1
            if first and tokens[first - 1].text == "*":
                first -= 1
            after = tokens[at + 2].text if at + 2 < len(tokens) else ")"
            before = tokens[first - 1].text if first else "("
            if after in (")", "|") and before in ("(", "|", "="):
                found.update(range(first, at))
        return found

    def reads(self, tokens, inside, live, high):
        narrow = self.narrow_groups(tokens, high)
        for index, token in enumerate(tokens):
            if index in inside or token.kind != "name" or token.text not in self.function.locals:
                continue
            before = tokens[index - 1].text if index else ""
            if before in (".", "->"):
                continue
            name = token.text
            if name in self.function.by_pointer:
                name = "*" + name
                if not self.uses:
                    continue
                live.add(name)
                if index not in narrow and self.wide(name):
                    live.add(name + HIGH)
                continue
            if not self.uses:
                continue
            live.add(name)
            member = index + 1 < len(tokens) and tokens[index + 1].text in ("->", ".", "[")
            if self.wide(name) and (member or index not in narrow or before == "&"):
                live.add(name + HIGH)

    def call(self, name, tokens, live, high):
        analysis, callee = self.analysis, self.analysis.functions[name]
        inner = tokens[2:-1]
        arguments = rp.split_top(inner, ",") if inner else []
        places = {}
        for index in callee.results:
            words = [token.text for token in arguments[index]]
            if len(words) == 2 and words[0] == "&" and words[1] in self.function.locals:
                places[index] = words[1]
            elif len(words) == 1 and words[0] in self.function.by_pointer:
                places[index] = "*" + words[0]
        wanted = {"R" + HIGH} if high else set()
        for index, place in places.items():
            out = "*" + callee.params[index].name
            if place in live:
                wanted.add(out)
            if place + HIGH in live:
                wanted |= {out, out + HIGH}
        if self.uses:
            analysis.wanted[name] |= wanted
        must = analysis.must[name]
        for index, place in places.items():
            out = "*" + callee.params[index].name
            if out in must:
                live.discard(place)
            if out + HIGH in must:
                live.discard(place + HIGH)
        summary = analysis.summary[name]
        for index, argument in enumerate(arguments):
            param = callee.params[index]
            if index in places:
                if not self.uses:
                    continue
                place, out = places[index], "*" + param.name
                if out in summary or out + HIGH in summary:
                    live.add(place)
                if out + HIGH in summary and self.wide(place):
                    live.add(place + HIGH)
            elif index in callee.results:
                live = self.evaluate(argument, live, True)
            else:
                value = param.name + HIGH in summary
                if param.name in summary or value or not rp.pure(argument):
                    live = self.evaluate(argument, live, value and analysis.types[name].get(param.name) not in ALL)
        return live


class Analysis:
    def __init__(self, functions, everything):
        """'everything': the functions whose callers may read all they give."""
        self.functions = functions
        self.types = {name: self.declared(function) for name, function in functions.items()}
        self.partials = {}
        self.wanted = {name: set() for name in functions}
        self.summary = {name: set() for name in functions}
        self.must = {name: set() for name in functions}
        slots = {name: self.slots(function) for name, function in functions.items()}
        for name in everything:
            self.wanted[name] |= slots[name] | {"R" + HIGH}
        changed = True
        while changed:
            changed = False
            for name, function in functions.items():
                missed = Halves(self, function, slots[name], uses=False).run()
                new = slots[name] - missed
                if new != self.must[name]:
                    self.must[name] = new
                    changed = True
        changed = True
        while changed:
            changed = False
            before = sum(map(len, self.wanted.values()))
            for name, function in functions.items():
                found = Halves(self, function, self.wanted[name]).run()
                own = {param.name for param in function.params if not param.result}
                own |= {"*" + function.params[index].name for index in function.results}
                new = {each for each in found if each.rstrip(HIGH) in own}
                if not new <= self.summary[name]:
                    self.summary[name] |= new
                    changed = True
            changed |= before != sum(map(len, self.wanted.values()))

    def slots(self, function):
        found = set()
        for index in function.results:
            out = "*" + function.params[index].name
            found.add(out)
            if self.types[function.name].get(out) not in ALL:
                found.add(out + HIGH)
        return found

    def declared(self, function):
        types = {}
        for param in function.params:
            words = param.text[:-len(param.name)].replace("const ", "").strip()
            if param.result:
                types["*" + param.name] = param.type
            else:
                types[param.name] = words

        def walk(statement):
            if statement.kind == "simple" and rp.is_declaration(statement.tokens):
                words = [token.text for token in statement.tokens]
                kind = next((word for word in words if word != "const"), "")
                for part in rp.split_top(statement.tokens, ","):
                    name = rp.declarator(part)
                    head = [token.text for token in rp.split_top(part, "=")[0]]
                    types[name] = "pointer" if "*" in head else kind
            for part in statement.parts:
                walk(part)
        walk(function.body)
        return types


def upper_halves(texts, fixed, frozen, counts):
    functions, named = functions_of(texts)
    program = solved(functions)
    everything = (set(fixed) | named | set(frozen) | held_by(program, frozen)) & set(functions)
    analysis = Analysis(functions, everything)
    edits = {}
    for (name, _), (statement, high) in analysis.partials.items():
        if high or name in frozen:
            continue
        function = functions[name]
        tokens = statement.tokens
        first, last = tokens[0].start, tokens[-1].end
        words = [token.text for token in tokens]
        at = next(index for index, word in enumerate(words) if word in ("=", "&="))
        target = function.text[first:tokens[at - 1].end]
        parts = rp.split_top(tokens[at + 1:], "|")
        if words[at] == "&=" or len(parts) == 1:
            value = "0u"
        else:
            other = parts[1]
            inner = [token.text for token in other]
            if len(inner) == 5 and inner[0] == "(" and inner[2] == "&" and inner[3] == "0xFFFFu":
                value = other[1].text
            else:
                value = function.text[other[0].start:other[-1].end]
                if len(inner) > 2 and inner[0] == "(" and rp.closing(other, 0) == len(other) - 1 \
                        and inner[1] not in rp.TYPE_WORDS:
                    value = value[1:-1]
        edits.setdefault(name, []).append((first, last, f"{target} = {value}"))
    for name, found in edits.items():
        function = functions[name]
        text = function.text
        for first, last, new in sorted(found, reverse=True):
            text = text[:first] + new + text[last:]
        texts[function.key] = text
        counts["upper halves no longer carried"] += len(found)


# ---- one result: returned ----

def returned(texts, header_text, fixed, frozen, facts, counts):
    functions, named = functions_of(texts)
    fixed = set(fixed) | named
    program = solved(functions, facts)
    held = held_by(program, frozen)
    sites = {}
    for key, site in program.sites.items():
        sites.setdefault(key[2], []).append((key, site))
    chosen = {}
    for name, function in functions.items():
        if len(function.results) != 1 or function.returns != "void" or name in fixed or name in frozen \
                or name in held or name not in sites:
            continue
        index = function.results[0]
        if function.params[index].type.startswith("video_") or (name, function.params[index].name) in program.escaped:
            continue
        if all(statement_line(functions[key[0]].text, key[1]) is not None for key, _ in sites[name]):
            chosen[name] = (index, index in program.inputs(name))
    calls = {}
    for name, (index, taken) in chosen.items():
        for (caller, at, _), (live, places, arguments) in sites[name]:
            calls.setdefault(caller, {})[at] = (name, live, places, arguments)
    written = {}
    for caller, found in calls.items():
        function = functions[caller]
        text = function.text
        for at in sorted(found, reverse=True):
            name, live, places, arguments = found[at]
            index, taken = chosen[name]
            end = text.index(";\n", at)
            values = [text[argument[0].start:argument[-1].end] for argument in arguments]
            words = values[index]
            place = words[1:] if words.startswith("&") else "*" + words
            if taken:
                wanted = index in live or index in program.base[name]
                pointer = functions[name].params[index].type.endswith("*")
                values[index] = place if wanted else "NULL" if pointer else "0"
            else:
                del values[index]
            new = f"{name}({', '.join(values)})"
            if index in live:
                new = f"{place} = {new}"
            text = text[:at] + new + text[end:]
        written[caller] = text
    for name, (index, taken) in chosen.items():
        key = functions[name].key
        text = written.get(name, functions[name].text)
        function = rp.Function(key, text, rp.Function.HEADER.search(text))
        plan = rp.Plan()
        plan.returned, plan.plain = {index}, {index}
        plan.by_value = {index} if taken else set()
        text = rp.own_locals(text, function, plan, Counter())
        text = re.sub(r"(?m)^\t+(\w+) = \1;\n", "", text)
        header_text = set_prototype(header_text, name, text)
        written[name] = text
        counts["single results returned"] += 1
    for name, text in written.items():
        texts[functions[name].key] = rp.tidy(text, functions[name].key, counts)
    return header_text


# ---- leftovers ----

def uses(body, name):
    return len(re.findall(rf"(?<![\w.>]){name}\b", body))


def folded(text, key, counts):
    """The function with the leftovers of parameters that became locals folded."""
    match = rp.Function.HEADER.search(text)
    head, body = text[:match.end()], text[match.end():]
    # a value taken and returned that went through a local of its own: the parameter is the local
    for found in re.finditer(r"(?m)^\t(u?int(?:8|16|32)_t) (\w+) = (\2_2);\n", body):
        name, taken = found[2], found[3]
        back = f"\t{taken} = {name};\n\treturn {taken};\n"
        if back in body and uses(body, taken) == 3 and len(re.findall(rf"\b{taken}\b", head[match.start():])) == 1:
            body = body.replace(found[0], "", 1).replace(back, f"\treturn {name};\n", 1)
            head = head[:match.start()] + re.sub(rf"\b{taken}\b", name, head[match.start():])
            text = rp.unnamed_locals(head + body, key)
            counts["leftovers folded"] += 1
            break
    while True:
        match = rp.Function.HEADER.search(text)
        head, body = text[:match.end()], text[match.end():]
        new = body
        top = rp.DECLARATIONS.match(new)
        declarations = new[:top.end()] if top else ""
        # in the declarations at the top no write reaches a read: one that starts from a local that is 0 is 0
        for found in re.finditer(r"(?<![\w.>*])(\w+) = (0|NULL)(?=[,;])", declarations):
            name, value = found[1], found[2]
            read = rf"= (?:\(u?int(?:8|16|32)_t\))?{name}(?=[,;])"
            later = declarations[found.end():]
            if re.search(read, later):
                new = declarations[:found.end()] + re.sub(read, f"= {value}", later) + new[top.end():]
                break
        else:
            # a local whose every write is "x = y;" for the next line alone
            names = re.findall(r"(?<![\w.>*])(\w+) = (?:0|NULL)(?=[,;])", declarations)
            for name in names:
                pairs = list(re.finditer(rf"(?m)^\t+{name} = (\w+);\n(?=\t+([^\n]*);\n)", new))
                if pairs and uses(new, name) == 1 + 2 * len(pairs) and all(
                        pair[1] != name and uses(pair[2], name) == 1
                        and re.search(rf"(?<![\w.>*&]){name}(?=[,)])", pair[2]) for pair in pairs):
                    for pair in reversed(pairs):
                        rest = re.sub(rf"(?<![\w.>*&]){name}(?=[,)])", pair[1], new[pair.end():], count=1)
                        new = new[:pair.start()] + rest
                    break
            else:
                # "T *x = NULL; x = f(x);"
                found = re.search(r"(?m)^(\t+)(struct \w+ \*)(\w+) = NULL;\n\1\3 = (\w+\()([^;\n]*)\);\n", new)
                if found and uses(found[5], found[3]) == 1:
                    arguments = re.sub(rf"(?<![\w.>]){found[3]}\b", "NULL", found[5])
                    new = new[:found.start()] + f"{found[1]}{found[2]}{found[3]} = {found[4]}{arguments});\n" \
                        + new[found.end():]
        if new == body:
            break
        counts["leftovers folded"] += 1
        text = rp.unnamed_locals(head + new, key)
    return text
