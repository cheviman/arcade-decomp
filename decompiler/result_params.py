"""
Name:        result_params.py
Description: takes out of the C the result parameters nothing reads, on the C's own text (memory.RESULT_PARAMS)
Version:     0.1.0
Created:     22-12-2026
Modified:    22-12-2026
Author:      Sebastian Toyos

A routine leaves values in registers and the C hands them back through pointers ("uint32_t *p_x"); a caller
that does not want them passes "&ignored". Here, over the C of the whole program:

 1. Liveness of every local and every "*p_x" of every function (its C is structured: no goto), with what a
    function hands back live where it ends only if some caller reads it after the call: the least fixed point
    over the call graph, so a value only handed back to be handed back again is dead. A value used only to
    work out dead values is dead too. A call kills a variable only where the callee writes it on every path.
 2. A result nobody reads, whose value as it comes in nobody reads either, is the function's own local.
 3. Where the calls mostly read none of the results (or mostly one): a plain function under the function's
    name, and the one with all of them under NAME_results; the plain one calls the other. Where every call is
    a plain one there is no second function: the function itself returns the one result, or nothing.

Left as they are: a function something other than a call of the C names (the runtime, a table of functions), a
caller of 'frozen' (its text does not change, and what it calls keeps its signature: the plain version is then
NAME_only), and two results that a call gives one variable while the function reads either.

'facts' ((function, parameter), memory.RESULT_UNREAD): the value the parameter comes in with reaches nothing the
function does (a path that cannot happen reads it, or only bits nothing uses do) - except itself, back through the
same parameter, which a fact never takes away: whoever reads that result still reads what came in.
"""
import re
from collections import Counter

TOKEN = re.compile(r"""
    (?P<space>\s+|/\*.*?\*/|//[^\n]*|^[ \t]*\#[^\n]*)
  | (?P<text>"(?:\\.|[^"\\])*"|'(?:\\.|[^'\\])*')
  | (?P<name>[A-Za-z_]\w*)
  | (?P<number>\d[\w.]*)
  | (?P<op><<=|>>=|\.\.\.|->|\+\+|--|<<|>>|<=|>=|==|!=|&&|\|\||\+=|-=|\*=|/=|%=|&=|\^=|\|=|[{}()\[\];,.?:&*+\-/%<>=!~^|])
""", re.S | re.X | re.M)
RET = -1    # the value a function returns, among what is read after a call of it
ASSIGN = {"=", "+=", "-=", "*=", "/=", "%=", "&=", "^=", "|=", "<<=", ">>="}
OPEN, CLOSE = {"(", "[", "{"}, {")", "]", "}"}
TYPE_WORDS = {"uint8_t", "uint16_t", "uint32_t", "uint64_t", "int8_t", "int16_t", "int32_t", "int64_t", "int",
              "unsigned", "signed", "char", "short", "long", "float", "double", "bool", "size_t", "struct", "union",
              "const", "volatile", "static", "void"}
# calls that only work out a value (anything else may do something: its arguments are read)
PURE = re.compile(r"sizeof|shl32|shr32|sar32|rol32|ror32|pointer_to|pointer_if_any|address_of|record_at|"
                  r"object_from_link|video_\w+_of|video_\w+_number|OBJECT|PLAYER|LINKED|[A-Z][A-Z0-9_]+")
# a value written to a result that is never NULL: an entry of the work RAM's
NOT_NULL = re.compile(r"= (?:pointer_to\(0x200000u \| [^;]*\)|(?:\(struct \w+ \*\))?&[^;]*);$")


class Token:
    __slots__ = ("kind", "text", "start", "end")

    def __init__(self, kind, text, start, end):
        self.kind, self.text, self.start, self.end = kind, text, start, end


def tokens_of(text, at=0):
    found = []
    while at < len(text):
        match = TOKEN.match(text, at)
        if match is None:
            raise SystemExit(f"RESULT_PARAMS: cannot read the C at {text[at:at + 60]!r}")
        if match.lastgroup != "space":
            found.append(Token(match.lastgroup, match.group(), match.start(), match.end()))
        at = match.end()
    return found


def closing(tokens, at):
    """The index of the token that closes the one at 'at'."""
    depth = 0
    for index in range(at, len(tokens)):
        if tokens[index].text in OPEN:
            depth += 1
        elif tokens[index].text in CLOSE:
            depth -= 1
            if depth == 0:
                return index
    raise SystemExit("RESULT_PARAMS: a bracket without its pair")


def split_top(tokens, separator):
    """'tokens' cut at each 'separator' outside brackets."""
    parts, depth, first = [], 0, 0
    for index, token in enumerate(tokens):
        if token.text in OPEN:
            depth += 1
        elif token.text in CLOSE:
            depth -= 1
        elif depth == 0 and token.text == separator:
            parts.append(tokens[first:index])
            first = index + 1
    parts.append(tokens[first:])
    return parts


def unary(tokens, index):
    """Whether the operator at tokens[index] ("*" or "&") takes one operand: nothing before it that could be
    the other, or a cast."""
    if index == 0:
        return True
    before = tokens[index - 1]
    if before.text == "]":
        return False
    if before.text != ")":
        return before.kind not in ("name", "number", "text") or before.text in ("return", "else", "do")
    depth, at = 0, index - 1
    while True:
        depth += tokens[at].text == ")"
        depth -= tokens[at].text == "("
        if not depth:
            break
        at -= 1
    if at and tokens[at - 1].text in ("if", "while", "for", "switch"):    # (the statement under it starts here)
        return True
    inside = tokens[at + 1:index - 1]
    return bool(inside) and inside[0].kind == "name" \
        and (inside[0].text in TYPE_WORDS or re.fullmatch(r"video_\w+_place", inside[0].text) is not None) \
        and (at == 0 or tokens[at - 1].text != "sizeof")


class Statement:
    """kind: block, if, while, do, for, switch, case, default, break, continue, return, simple."""

    def __init__(self, kind, tokens=(), parts=(), start=0, end=0):
        self.kind, self.tokens, self.parts, self.start, self.end = kind, list(tokens), list(parts), start, end
        self.label = ""
        self.braced = False    # (stands in a list of statements: can be taken out on its own)


def parse(tokens, at):
    """(the statement that starts at tokens[at], the index after it)."""
    token = tokens[at]
    word = token.text
    if word == "{":
        end = closing(tokens, at)
        inner, index = [], at + 1
        while index < end:
            statement, index = parse(tokens, index)
            statement.braced = True
            inner.append(statement)
        return Statement("block", parts=inner, start=token.start, end=tokens[end].end), end + 1
    if word in ("if", "while", "switch", "for"):
        close = closing(tokens, at + 1)
        body, after = parse(tokens, close + 1)
        parts = [body]
        if word == "if" and after < len(tokens) and tokens[after].text == "else":
            other, after = parse(tokens, after + 1)
            parts.append(other)
        return Statement(word, tokens[at + 2:close], parts, token.start, tokens[after - 1].end), after
    if word == "do":
        body, after = parse(tokens, at + 1)
        close = closing(tokens, after + 1)
        return Statement("do", tokens[after + 2:close], [body], token.start, tokens[close + 1].end), close + 2
    if word in ("case", "default"):
        index = at
        while tokens[index].text != ":":
            index += 1
        found = Statement(word, start=token.start, end=tokens[index].end)
        found.label = " ".join(each.text for each in tokens[at + 1:index])
        return found, index + 1
    index, depth = at, 0
    while depth or tokens[index].text != ";":
        depth += tokens[index].text in OPEN
        depth -= tokens[index].text in CLOSE
        index += 1
    if word in ("break", "continue", "return"):
        return Statement(word, tokens[at + 1:index], start=token.start, end=tokens[index].end), index + 1
    return Statement("simple", tokens[at:index], start=token.start, end=tokens[index].end), index + 1


def every_value(switch):
    """Whether a switch on "e & (A | B)" has a case for each of the four values: no way past its cases."""
    words = [token.text for token in switch.tokens]
    if len(words) < 7 or words[-1] != ")" or words[-5] != "(" or words[-6] != "&" or words[-3] != "|":
        return False
    first, second = words[-4], words[-2]
    labels = set()

    def collect(statement):
        if statement.kind == "case":
            labels.add(statement.label)
        elif statement.kind != "switch":
            for part in statement.parts:
                collect(part)
    collect(switch.parts[0])
    return {"0u", first, second, f"{first} | {second}"} <= labels


class Param:
    def __init__(self, text):
        self.text = text.strip()
        self.name = re.search(r"(\w+)\s*(?:\[\w*\])?$", self.text).group(1)
        self.result = self.name.startswith("p_") and not self.text.startswith("const ") \
            and self.text[:-len(self.name)].rstrip().endswith("*")
        if self.result:
            self.type = self.text[:-len(self.name)].rstrip()[:-1].rstrip()    # what it points at
            self.local = self.name[2:]

    def declaration(self, name):
        if not self.result:
            self.type = self.text[:-len(self.name)].rstrip()
            if self.type.startswith("const "):    # (it is set where it was passed: no constant)
                self.type = self.type[6:]
        if self.type.endswith("*"):
            return f"{self.type}{name} = NULL"
        if re.fullmatch(r"u?int(?:8|16|32|64)_t|bool|int|float", self.type):
            return f"{self.type} {name} = 0"
        return f"{self.type} {name} = {{ 0 }}"


class Function:
    HEADER = re.compile(r"^(?P<ret>[A-Za-z][\w \t\*]*?)\b(?P<name>\w+)\((?P<params>[^\n]*)\)\n\{", re.M)

    def __init__(self, key, text, match):
        self.key, self.text, self.match = key, text, match
        self.name, self.returns = match.group("name"), match.group("ret").strip()
        params = match.group("params").strip()
        self.params = [] if params in ("", "void") else [Param(each) for each in params.split(",")]
        self.results = [index for index, param in enumerate(self.params) if param.result]
        self.by_pointer = {self.params[index].name: index for index in self.results}
        brace = match.end() - 1
        self.tokens = tokens_of(text, brace)
        self.body, after = parse(self.tokens, 0)
        self.locals = set(param.name for param in self.params)
        self.declare(self.body)

    def declare(self, statement):
        if statement.kind == "simple" and is_declaration(statement.tokens):
            for part in split_top(statement.tokens, ","):
                name = declarator(part)
                if name:
                    self.locals.add(name)
        if statement.kind == "for":
            first = split_top(statement.tokens, ";")[0]
            if is_declaration(first):
                self.locals.add(declarator(first))
        for part in statement.parts:
            self.declare(part)


def is_declaration(tokens):
    if not tokens or tokens[0].kind != "name":
        return False
    if tokens[0].text in TYPE_WORDS:
        return True
    return len(tokens) > 1 and tokens[1].kind == "name"    # (a typedef's name and the variable's)


def declarator(part):
    """The name one declarator of a declaration declares."""
    name = None
    for token in split_top(part, "=")[0]:
        if token.text == "[":
            break
        if token.kind == "name":
            name = token.text
    return name


class Live:
    """One backward pass of liveness over a function. The variables are the names of its locals and
    parameters; "*p_x" is what a result parameter points at."""

    def __init__(self, program, function, ends, uses=True, record=None):
        self.program, self.function, self.ends = program, function, frozenset(ends)
        self.uses, self.record = uses, record
        self.breaks, self.continues, self.cases = [], [], []
        self.ret = RET in self.ends

    def run(self):
        return self.statement(self.function.body, set(self.ends))

    def statement(self, statement, live):
        kind = statement.kind
        if kind == "block":
            at = len(statement.parts) - 1
            while at >= 0:
                part = statement.parts[at]
                made = self.allocation(statement.parts[at - 1], part) if at and part.kind == "if" else None
                if made:
                    at -= 1
                    live = self.allocated(statement.parts[at], part, live, *made)
                else:
                    live = self.statement(part, live)
                at -= 1
            return live
        if kind == "simple":
            return self.simple(statement.tokens, live, statement)
        if kind == "return":
            return self.value(statement.tokens, set(self.ends), self.ret)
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
            return self.expression(statement.tokens, then | other)
        if kind == "switch":
            self.breaks.append(set(live))
            self.cases.append([])
            self.statement(statement.parts[0], set(live))
            found, cases = set(), self.cases.pop()
            self.breaks.pop()
            for _, at in cases:
                found |= at
            if not any(case == "default" for case, _ in cases) and not every_value(statement):
                found |= live
            return self.expression(statement.tokens, found)
        # loops, until nothing more is live at their start
        head = set()
        if kind == "for":
            first, test, step = split_top(statement.tokens, ";")
        while True:
            if kind == "while":
                self.breaks.append(set(live))
                self.continues.append(set(head))
                body = self.statement(statement.parts[0], set(head))
                new = self.expression(statement.tokens, body | live)
            elif kind == "do":
                test_live = self.expression(statement.tokens, head | live)
                self.breaks.append(set(live))
                self.continues.append(set(test_live))
                new = self.statement(statement.parts[0], set(test_live))
            else:
                again = self.simple(step, set(head), None) if step else set(head)
                self.breaks.append(set(live))
                self.continues.append(set(again))
                body = self.statement(statement.parts[0], set(again))
                new = self.expression(test, body | live) if test else body
            self.breaks.pop()
            self.continues.pop()
            if new <= head:
                break
            head |= new
        if kind == "for" and first:
            head = self.simple(first, head, None)
        return head

    def allocation(self, call, test):
        """(the object, whether the if's own branch is the one with it) where 'test' looks at the count of the
        allocation just made (program.allocators: an allocator writes the object where the count it hands back
        is not 0, and else leaves what was there). The call is the statement itself, or the block that receives
        the object in a variable set to &unwritten and copies it on."""
        kept = None
        if call.kind == "block" and len(call.parts) == 4 and call.parts[3].kind == "if" \
                and call.parts[3].parts[0].kind == "simple":
            copy = [token.text for token in call.parts[3].parts[0].tokens]
            call, kept = call.parts[2], copy
        if call.kind != "simple":
            return None
        found = self.calls(call.tokens)
        if len(found) != 1 or found[0][0] != 0 or found[0][1] != len(call.tokens) - 1 \
                or found[0][2] not in self.program.allocators:
            return None
        arguments = self.arguments(call.tokens)
        at_count, at_object = self.program.allocators[found[0][2]]
        count = self.place(arguments[at_count])
        made = self.place(arguments[at_object])
        if kept is not None:    # "x = address_of(made);"
            name = arguments[at_object][-1].text
            if kept[-4:] != ["address_of", "(", name, ")"]:
                return None
            made = "".join(kept[:-5])
            if made.lstrip("*") not in self.function.locals:
                return None
        words = [token.text for token in test.tokens]
        if words[:3] == ["(", "uint8_t", ")"]:    # (the stack holds 0x88 numbers: a byte says the same)
            words = words[3:]
        if count is None or made is None:
            return None
        said = [count] if count[0] != "*" else ["*", count[1:]]
        if words[:len(said)] != said:
            return None
        words = words[len(said):]
        if words[:2] not in (["!=", "0u"], ["==", "0u"]) or len(words) > 2 and (words[2] != "&&" or words[0] == "=="):
            return None
        return made, words[0] == "!="

    def allocated(self, call, test, live, made, then_has_it):
        """The liveness before an allocation and the if that looks at it: on the path where there is an object,
        what was in its variable before the allocation is read by nobody."""
        paths = [self.statement(test.parts[0], set(live)),
                 self.statement(test.parts[1], set(live)) if len(test.parts) > 1 else set(live)]
        paths = [self.statement(call, self.expression(test.tokens, path)) for path in paths]
        paths[0 if then_has_it else 1].discard(made)
        return paths[0] | paths[1]

    def variable(self, tokens):
        """The variable 'tokens' are, or None: "x", "*p_x" or "(*p_x)"."""
        words = [token.text for token in tokens]
        if len(words) > 2 and words[0] == "(" and words[-1] == ")":
            words = words[1:-1]
        if len(words) == 1 and words[0] in self.function.locals:
            return words[0]
        if len(words) == 2 and words[0] == "*" and words[1] in self.function.by_pointer:
            return "*" + words[1]
        return None

    def pure(self, tokens):
        for index, token in enumerate(tokens[:-1]):
            if token.kind == "name" and tokens[index + 1].text == "(" and token.text not in TYPE_WORDS \
                    and not PURE.fullmatch(token.text):
                return False
            if token.text in ("++", "--") or token.text in ASSIGN:
                return False
        return not tokens or tokens[-1].text not in ("++", "--")

    def simple(self, tokens, live, statement):
        if not tokens:
            return live
        if is_declaration(tokens):
            for part in reversed(split_top(tokens, ",")):
                sides = split_top(part, "=")
                name = declarator(part)
                if len(sides) == 1:
                    live.discard(name)
                    continue
                value = sides[1]
                wanted = name in live
                live.discard(name)
                live = self.value(value, live, wanted)
            return live
        depth = 0
        for index, token in enumerate(tokens):
            depth += token.text in OPEN
            depth -= token.text in CLOSE
            if depth == 0 and token.text in ASSIGN:
                target, value = tokens[:index], tokens[index + 1:]
                name = self.variable(target)
                if name is None:    # a store
                    live = self.value(value, live, True)
                    return self.expression(target, live)
                wanted = name in live
                live.discard(name)
                if token.text != "=" and (wanted or not self.pure(value)):
                    live.add(name)
                return self.value(value, live, wanted)
        if len(tokens) > 1 and (tokens[-1].text in ("++", "--") or tokens[0].text in ("++", "--")):
            target = tokens[:-1] if tokens[-1].text in ("++", "--") else tokens[1:]
            name = self.variable(target)
            if name is not None:
                return live
        return self.value(tokens, live, False)

    def value(self, tokens, live, wanted):
        """'tokens' worked out for something that is read ('wanted') or not: nothing where it does nothing."""
        calls = self.calls(tokens)
        if len(calls) == 1 and calls[0][0] == 0 and calls[0][1] == len(tokens) - 1:
            return self.call(calls[0][2], tokens, live, wanted)
        if wanted or not self.pure(tokens):
            return self.expression(tokens, live)
        return live

    def calls(self, tokens):
        """The outermost calls of 'tokens' of functions of the program: (first token, the closing one, name)."""
        found, index = [], 0
        while index < len(tokens) - 1:
            token = tokens[index]
            if token.kind == "name" and tokens[index + 1].text == "(" and token.text in self.program.functions \
                    and (index == 0 or tokens[index - 1].text not in (".", "->")):
                end = closing(tokens, index + 1)
                found.append((index, end, token.text))
                index = end + 1
            else:
                index += 1
        return found

    def expression(self, tokens, live):
        calls = self.calls(tokens)
        inside = set()
        for first, end, _ in calls:
            inside.update(range(first, end + 1))
        live = self.reads(tokens, inside, live)
        for first, end, name in reversed(calls):
            live = self.call(name, tokens[first:end + 1], live, True)
        return live

    def reads(self, tokens, inside, live):
        for index, token in enumerate(tokens):
            if index in inside or token.kind != "name":
                continue
            before = tokens[index - 1].text if index else ""
            if before in (".", "->") or token.text not in self.function.locals:
                continue
            name = token.text
            if name in self.function.by_pointer:
                if before == "*" and unary(tokens, index - 1):
                    if self.uses:
                        live.add("*" + name)
                else:    # the pointer itself goes somewhere else: it cannot be followed
                    self.program.escaped.add((self.function.name, name))
                    if self.uses:
                        live.add("*" + name)
                continue
            if before == "&" and unary(tokens, index - 1):
                self.program.escaped.add((self.function.name, name))
            if self.uses:
                live.add(name)
        return live

    def arguments(self, tokens):
        """The arguments of a call's tokens (name ... closing bracket)."""
        inner = tokens[2:-1]
        return split_top(inner, ",") if inner else []

    def place(self, argument):
        """What a result argument names: (a variable of this function or None where it is something else)."""
        words = [token.text for token in argument]
        if len(words) == 2 and words[0] == "&" and words[1] in self.function.locals:
            return words[1]
        if len(words) == 1 and words[0] in self.function.by_pointer:
            return "*" + words[0]
        return None

    def call(self, name, tokens, live, used):
        program, callee = self.program, self.program.functions[name]
        arguments = self.arguments(tokens)
        if len(arguments) != len(callee.params):
            raise SystemExit(f"RESULT_PARAMS: {self.function.name} passes {name} {len(arguments)} arguments")
        places = {index: self.place(arguments[index]) for index in callee.results}
        read = {index for index, place in places.items()
                if place is None or place in live or self.escapes(place)}
        if used and callee.returns != "void":
            read.add(RET)
        if self.record is not None:
            site = self.record.setdefault("sites", {}).setdefault((tokens[0].start, name), [set(), places, arguments])
            site[0] |= read
        # what it reads as it comes in: for what it does, and for what is read of this call
        wanted = set(program.base[name])
        for index in read:
            wanted |= program.passes[name].get(index, set())
        for index, place in places.items():
            if place is not None and index in program.must[name]:
                live.discard(place)
        for index, argument in enumerate(arguments):
            place = places.get(index)
            if place is not None:
                if self.uses and (index in wanted or self.escapes(place)):
                    live.add(place)
            elif index in callee.results:    # a place that is something else: what names it is read
                live = self.expression(argument, live)
            else:
                live = self.value(argument, live, index in wanted)
        return live

    def escapes(self, place):
        return (self.function.name, place.lstrip("*")) in self.program.escaped


class Program:
    def __init__(self, functions, facts=(), allocators=()):
        self.functions = functions
        self.allocators = dict(allocators)    # name -> (its count parameter, its object parameter)
        self.facts = set(facts)
        for name, param in self.facts:
            if name not in functions or param not in {each.name for each in functions[name].params}:
                raise SystemExit(f"RESULT_UNREAD: no parameter {param} of {name}")
        self.escaped = set()
        self.must = {name: set() for name in functions}      # results written on every path
        self.base = {name: set() for name in functions}      # results whose value as it comes in is read anyway
        self.passes = {name: {} for name in functions}       # and, by result, for what comes back in that one
        self.needed = {name: set() for name in functions}    # results some caller reads
        self.sites = {}                                      # (caller, place, callee) -> [live, places, args]

    def ends(self, function, results):
        return {"*" + function.params[index].name if index != RET else RET for index in results}

    def entry(self, function, results, uses=True):
        return Live(self, function, self.ends(function, results), uses).run()

    def solve(self):
        changed = True
        while changed:
            changed = False
            for name, function in self.functions.items():
                missed = self.entry(function, function.results, uses=False)
                new = {index for index in function.results if "*" + function.params[index].name not in missed}
                if new != self.must[name]:
                    self.must[name] = new
                    changed = True
        changed, rounds = True, 0
        while changed:
            changed, rounds = False, rounds + 1
            escaped = len(self.escaped)
            for name, function in self.functions.items():
                new = self.inputs_for(function, ())
                if not new <= self.base[name]:
                    self.base[name] |= new
                    changed = True
                for index in function.results + [RET] * (function.returns != "void"):
                    new = self.inputs_for(function, (index,))
                    if not new <= self.passes[name].get(index, set()):
                        self.passes[name][index] = self.passes[name].get(index, set()) | new
                        changed = True
                record = {}
                Live(self, function, self.ends(function, self.needed[name]), record=record).run()
                for (at, callee), (live, places, arguments) in record.get("sites", {}).items():
                    self.sites[name, at, callee] = [live, places, arguments]
                    if not live <= self.needed[callee]:
                        self.needed[callee] |= live
                        changed = True
            changed |= len(self.escaped) != escaped
        return rounds

    def inputs_for(self, function, results):
        """The parameters of 'function' whose value as it comes in is read (what a result one points at), when
        'results' are read after it."""
        start = self.entry(function, results)
        found = {index for index, param in enumerate(function.params)
                 if ("*" + param.name if param.result else param.name) in start}
        unread = {index for index, param in enumerate(function.params) if (function.name, param.name) in self.facts}
        if unread & found:    # (a fact: its value as it comes in only goes back, in its own result)
            found -= unread - set(results)
        return found

    def inputs(self, name):
        """The same with all that its callers read."""
        found = set(self.base[name])
        for index in self.needed[name]:
            found |= self.passes[name].get(index, set())
        return found


class Plan:
    def __init__(self):
        self.gone = set()        # results that are the function's own locals
        self.unused = set()      # parameters by value nobody reads: locals too
        self.void = False        # nobody reads what it returns
        self.by_value = set()    # results the plain version takes by value: what comes in is read
        self.wanted = {}          # by plain call: those it has to pass (0 for the rest)
        self.returned = set()    # the result the plain version returns; the rest of 'plain' it takes as pointers
        self.plain = None        # None: no plain version; else the set of results it has
        self.full = None         # the name of the one with results, where both are written
        self.plain_name = None
        self.sites = set()       # keys of the calls that go to the plain one


def plans(program, fixed, frozen, seconds):
    """What is done with each function that has results."""
    by_callee = {}
    for key, site in program.sites.items():
        by_callee.setdefault(key[2], []).append((key, site))
    held = set()    # callees of a frozen caller: their signature stays
    for caller, _, callee in program.sites:
        if caller in frozen:
            held.add(callee)
    found = {}
    for name, function in program.functions.items():
        if name in fixed or name in frozen:
            continue
        sites = by_callee.get(name, [])
        if not sites:
            continue
        plan = found[name] = Plan()
        # two results a call gives one variable: as they are, where the function reads either
        aliased = set()
        for _, (_, places, arguments) in sites:
            texts = [" ".join(token.text for token in arguments[index]) for index in function.results]
            aliased |= {index for index, text in zip(function.results, texts) if texts.count(text) > 1}
        aliased = aliased if aliased & program.inputs(name) else set()
        needed = program.needed[name]
        if name not in held:
            plan.gone = {index for index in function.results
                         if index not in needed and index not in program.inputs(name) and index not in aliased
                         and (name, function.params[index].name) not in program.escaped}
        if name not in held:
            inputs = program.inputs(name)
            plan.unused = {index for index, param in enumerate(function.params)
                           if not param.result and index not in inputs and (name, param.name) not in program.escaped
                           and all(pure(arguments[index]) for _, (_, _, arguments) in sites)}
            plan.void = function.returns != "void" and RET not in needed
        returns = "void" if plan.void else function.returns
        left = [index for index in function.results if index not in plan.gone]
        if not left or aliased:
            continue
        # the results the plain version keeps: those that leave the fewest arguments in the calls
        def saved(kept):
            return sum(live - {RET} <= kept for _, (live, _, _) in sites) * (len(left) - len(kept))
        choices = [set()] + [{index} for index in left] \
            + [set(live - {RET}) for _, (live, _, _) in sites if live - {RET} <= set(left)]
        kept = max(choices, key=lambda choice: (saved(choice), -len(choice), sorted(choice)))
        returned, null_return = set(), False    # (the one it returns; the rest of 'kept' stay pointers)
        if len(kept) == 1 and returns == "void" \
                and all(places[next(iter(kept))] is not None for _, (_, places, _) in sites):
            index = next(iter(kept))
            param = function.params[index]
            written = [line.strip() for line in function.text.split("\n")
                       if re.match(rf"\s*\*{param.name} = ", line)]
            forwarded = len(re.findall(rf"(?<![\w*]){param.name}\b", function.text[function.match.end():]))
            if index in program.must[name]:
                # (a pointer that comes in too stays a pointer: "v = f(v)" says less than "f(&v)")
                if not param.type.endswith("*") or "*" + param.name not in program.entry(function, kept):
                    returned = set(kept)
            elif param.type.endswith("*") and written and not forwarded \
                    and all(NOT_NULL.search(line) for line in written) \
                    and "*" + param.name not in program.entry(function, set()) \
                    and all(index not in live or key[0] not in frozen
                            and tested_after(program.functions[key[0]], key[1], places[index])
                            for key, (live, _, places) in sites if live - {RET} <= kept):
                # (NULL for "nothing written": only where every caller that reads it tests for that)
                returned, null_return = set(kept), True
        # what the plain version has to be given by value: the values as they come in that are read, for what it
        # does or for what it gives back
        start = program.entry(function, kept)
        by_value = {index for index in left if "*" + function.params[index].name in start
                    and (index not in kept or index in returned and not null_return)}
        if any(function.params[index].type.startswith("video_") or (name, function.params[index].name) in program.escaped
               for index in by_value):
            continue
        plain = {key for key, (live, places, _) in sites
                 if live - {RET} <= kept and key[0] not in frozen
                 and all(places[index] is not None for index in by_value)}
        if not plain:
            continue
        plan.returned = returned
        plan.by_value = by_value
        for key, (live, places, _) in sites:
            wanted = set(program.base[name])
            for index in live:
                wanted |= program.passes[name].get(index, set())
            plan.wanted[key] = wanted | (returned & by_value if live & returned else set())
        everywhere = len(plain) == len(sites) and name not in held
        if everywhere:
            plan.gone = set(function.results) - kept
            plan.plain, plan.plain_name = kept, name
        else:
            plan.plain, plan.sites = kept, plain
            # (symbols.txt's "variant" lines name the second of the two)
            plan.plain_name = seconds.get(name, name + "_only") if name in held else name
            plan.full = name if name in held else seconds.get(name, name + "_results")
            if (plan.full if name not in held else plan.plain_name) in program.functions:
                raise SystemExit(f"RESULT_PARAMS: {name}'s second name is taken")
        plan.sites = plain
    return found


def pure(tokens):
    return Live.pure(None, tokens)


def tested_after(caller, at, argument):
    """Whether the call at 'at' gives its result to a variable set to &unwritten just before it, whose test
    against &unwritten is the next line: the idiom UNWRITTEN rewrites."""
    words = [token.text for token in argument]
    if len(words) != 2 or words[0] != "&":
        return False
    text, name = caller.text, words[1]
    end = text.index(";\n", at) + 2
    return re.search(rf"\{{\n\t+struct object unwritten;\n\t+struct object \*{name} = &unwritten;\n\t+$", text[:at]) is not None \
        and re.match(rf"\t+if \({name} != &unwritten\)\n", text[end:]) is not None


def declarations(params, names):
    """The lines that declare a local for each of 'params' under 'names'."""
    by_type = {}
    for param, name in zip(params, names):
        text = param.declaration(name)
        by_type.setdefault(param.type, []).append(text if not by_type.get(param.type)
                                                  else text[len(param.type):].strip())
    return ["\t" + ", ".join(each) + ";" for each in by_type.values()]


def header(function, name, params, returns):
    return f"{returns}{'' if returns.endswith('*') else ' '}{name}({', '.join(p.text for p in params) or 'void'})"


def local_names(function, params):
    """A name for each result parameter as the function's own local, free in its text."""
    taken = {token.text for token in function.tokens if token.kind == "name"} | {p.name for p in function.params}
    found = []
    for param in params:
        name, number = param.local, 1
        while name in taken or name in TYPE_WORDS:
            number += 1
            name = f"{param.local}_{number}"
        taken.add(name)
        found.append(name)
    return found


def line_bounds(text, start, end):
    """[start, end) widened to whole lines where nothing else is on them."""
    first = text.rfind("\n", 0, start) + 1
    last = text.find("\n", end)
    last = len(text) if last < 0 else last + 1
    if not text[first:start].strip() and not text[end:last].strip():
        return first, last
    return None


def rewrite_calls(program, function, plan_of, counts):
    """The function's text with its calls as the plans have them."""
    text = function.text
    edits = []
    for (caller, at, callee), (live, places, arguments) in program.sites.items():
        if caller != function.name or callee not in plan_of:
            continue
        plan, target = plan_of[callee], program.functions[callee]
        end = closing_at(function, at)
        plain = (caller, at, callee) in plan.sites
        values = []
        for index, argument in enumerate(arguments):
            if plain and index in plan.by_value:
                words = [token.text for token in argument]
                values.append((words[1] if words[0] == "&" else "*" + words[0])
                              if index in plan.wanted[caller, at, callee] else "0")
                continue
            if index in plan.gone or index in plan.unused \
                    or plain and index in target.results and (index not in plan.plain or index in plan.returned):
                continue
            values.append(text[argument[0].start:argument[-1].end])
        name = plan.plain_name if plain else plan.full or callee
        new = f"{name}({', '.join(values)})"
        if plan.returned and (plain or plan.full is None):
            index = next(iter(plan.returned))
            if index in live:
                argument = [token.text for token in arguments[index]]
                where = argument[1] if argument[0] == "&" else "*" + argument[0]
                new = f"{where} = {new}"
        elif plan.void:
            assigned = re.search(r"(?:^|\n)\t+([\w*]+) = $", text[:at])
            if assigned:
                at = assigned.start(1)
        if new != text[at:end]:
            edits.append((at, end, new))
            if plain:
                counts["calls of a plain version"] += 1
    for at, end, new in sorted(edits, reverse=True):
        text = text[:at] + new + text[end:]
    return text


def closing_at(function, at):
    index = next(index for index, token in enumerate(function.tokens) if token.start == at)
    return function.tokens[closing(function.tokens, index + 1)].end


def renamed(body, names):
    """'body' with each result parameter of 'names' as a variable of its own: "*p_x" is x, "p_x" is &x."""
    tokens, edits = tokens_of(body), []
    for index, token in enumerate(tokens):
        if token.text not in names or index and tokens[index - 1].text in (".", "->"):
            continue
        own = names[token.text]
        if index and tokens[index - 1].text == "*" and unary(tokens, index - 1):
            first, last = tokens[index - 1].start, token.end
            if index > 1 and tokens[index - 2].text == "(" and tokens[index + 1].text == ")" \
                    and (index == 2 or tokens[index - 3].kind not in ("name",)):
                first, last = tokens[index - 2].start, tokens[index + 1].end
            edits.append((first, last, own))
        else:
            edits.append((token.start, token.end, "&" + own))
    for first, last, new in reversed(edits):
        body = body[:first] + new + body[last:]
    return body


def without_values(body):
    """'body' of a function whose value nobody reads: its returns give none."""
    def one(match):
        indent, value = match[1], match[2]
        if pure(tokens_of(value)):
            return f"{indent}return;"
        if match.string[:match.start()].rstrip().endswith(("{", ";", "}", ":")):
            return f"{indent}{value};\n{indent}return;"
        return f"{indent}{{\n{indent}\t{value};\n{indent}\treturn;\n{indent}}}"
    body = re.sub(r"(?m)^(\t+)return ([^;]+);", one, body)
    return re.sub(r"\n\treturn;\n\}", "\n}", body)


# the types a declaration starts with, and the declarations a function's body starts with
TYPES = r"struct \w+|union \w+|u?int(?:8|16|32|64)_t|bool|int|char|float|video_\w+"
DECLARATIONS = re.compile(rf"\n(?:\t(?:const )?(?:{TYPES}) [^\n(]*(?:\([^\n]*)?;\n|\n)*")


def check_zeros(old, new, name):
    """Fails where a variable read by the function's text became the constant 0 or NULL anywhere but in the
    declarations at its top: elsewhere a write of it can reach that read."""
    def statements(text):
        text = text[Function.HEADER.search(text).end():]
        text = re.sub(r"(?<![\w)\] ])\*p_(\w+)|(?<=[=(,{] )\*p_(\w+)|(?<=\t)\*p_(\w+)",
                      lambda m: m[1] or m[2] or m[3], text)
        top = DECLARATIONS.match(text)
        found = Counter(), Counter()
        for one in re.finditer(r"(?m)^\t+([^=\n]*?[^=!<>+\-*/&|^ \n]) = (\w+);$", text[top.end():] if top else text):
            found[one[2] in ("0", "NULL")][one[1]] += 1
        return found
    (old_read, old_zero), (new_read, new_zero) = statements(old), statements(new)
    for target in new_zero:
        if new_zero[target] > old_zero[target] and old_read[target] > new_read[target]:
            raise SystemExit(f"RESULT_PARAMS: {name}: what '{target}' was given became a constant")


def own_locals(text, function, plan, counts):
    """'text' of the function with the results of 'plan.gone' and 'plan.plain' (where the function itself is the
    plain one) as its own locals, the one it keeps returned."""
    returned = plan.returned if plan.full is None else set()
    local = sorted(plan.gone | returned | plan.unused)
    if not local and plan.full is None and not plan.void:
        return text
    params = [function.params[index] for index in local]
    names = local_names(function, [param for param in params if param.result])
    names = [names.pop(0) if param.result else param.name for param in params]
    own_of = dict(zip(local, names))
    given = plan.by_value if plan.plain is not None and plan.full is None else set()
    left = [param for index, param in enumerate(function.params) if index not in local or index in given]
    returns, name = "void" if plan.void else function.returns, plan.full or function.name
    if returned:
        returns = function.params[next(iter(returned))].type
    match = Function.HEADER.search(text)
    head, body = text[:match.start()], text[match.end():]
    if plan.void:
        body = without_values(body)
    body = renamed(body, {param.name: own for param, own in zip(params, names) if param.result})
    for param, own in zip(params, names):
        if not param.result and own != param.name:
            body = re.sub(rf"(?<![\w.>]){param.name}\b", own, body)
    if returned:
        value = names[local.index(next(iter(returned)))]
        body = re.sub(r"\breturn;", f"return {value};", body)
        closing_brace = body.rindex("}")
        before = body[:closing_brace].rstrip("\n")
        if not before.split("\n")[-1].startswith("\treturn "):
            before += f"\n\treturn {value};"
        body = before + "\n" + body[closing_brace:]
    inside = [(param, own) for index, param, own in zip(local, params, names) if index not in given]
    if inside:
        # one that only starts another declaration's variable, with a value nothing reads: that one starts with 0
        for param, own in list(inside):
            read = re.findall(rf"(?<![\w.>]){own}\b", body)
            # (only in the declarations at the top: no write can reach a read there)
            top = DECLARATIONS.match(body)
            start = re.compile(rf"(?m)^(\t(?:const )?(?:{TYPES}) [^\n(]*?= ){own}(?=[;,])").search(body, 0, top.end())
            written = re.findall(rf"(?m)^\t+{own} = [^;\n]*;", body)    # (they feed only themselves)
            if len(read) == 1 + sum(len(re.findall(rf"(?<![\w.>]){own}\b", line)) for line in written) and start:
                body = body[:start.start()] + start.group(1) + ("NULL" if param.declaration(own).endswith("= NULL") else "0") \
                    + body[start.end():]
                if not written:
                    inside.remove((param, own))
        lines = body.split("\n")
        at = 1
        while at < len(lines) and re.match(r"\t(?:const )?(?:struct \w+|\w+) \*?\w+(?: = [^;(]*)?(?:, \*?\w+(?: = [^;(]*)?)*;$",
                                           lines[at]):
            at += 1
        if inside and at == 1:
            lines[1:1] = declarations(*zip(*inside)) + [""]
        elif inside:    # (before a declaration that starts from one of them)
            used = "|".join(own for _, own in inside)
            at = next((line for line in range(1, at) if re.search(rf"= [^;]*\b(?:{used})\b", lines[line])), at)
            lines[at:at] = declarations(*zip(*inside))
        body = "\n".join(lines)
    counts["results made locals"] += len(plan.gone)
    counts["results returned"] += len(returned)
    left = [Param(f"{param.type}{'' if param.type.endswith('*') else ' '}{own_of[index]}") if index in given else param
            for index, param in enumerate(function.params) if index not in local or index in given]
    return head + header(function, name, left, returns) + "\n{" + body


def plain_version(function, plan):
    """The plain function that calls the one with the results."""
    kept = next(iter(plan.returned), None)
    taken = {param.name for index, param in enumerate(function.params)
             if index not in plan.gone and index not in plan.unused and index not in function.results}
    params, values, rest, names = [], [], [], {}
    for index, param in enumerate(function.params):
        if index in plan.gone or index in plan.unused:
            continue
        if index not in function.results:
            params.append(param)
            values.append(param.name)
            continue
        if index in plan.plain and index not in plan.returned:    # (a pointer of its own too)
            params.append(param)
            values.append(param.name)
            continue
        name = param.local
        while name in taken:
            name += "_2"
        taken.add(name)
        names[index] = name
        values.append("&" + name)
        if index in plan.by_value:
            params.append(Param(f"{param.type}{'' if param.type.endswith('*') else ' '}{name}"))
        else:
            rest.append(index)
    returns = function.params[kept].type if kept is not None else "void" if plan.void else function.returns
    call = f"{plan.full}({', '.join(values)});"
    lines = declarations([function.params[index] for index in rest], [names[index] for index in rest])
    lines += [""] if lines else []
    if kept is not None:
        lines += [f"\t{call}", f"\treturn {names[kept]};"]
        what = f"/* {plan.full}, for the calls that want only its {function.params[kept].name}. */"
    else:
        lines += [f"\treturn {call}" if returns != "void" else f"\t{call}"]
        wanted = [function.params[index].name for index in sorted(plan.plain)]
        what = f"/* {plan.full}, for the calls that want only its {' and '.join(wanted)}. */" if wanted \
            else f"/* {plan.full}, for the calls that want none of its results. */"
    head = header(function, plan.plain_name, params, returns)
    return what + "\n" + head + "\n{\n" + "\n".join(lines) + "\n}\n", head + ";"


def tidy(text, key, counts):
    """A function after its calls changed: the statements that only work out values nothing reads, and the
    locals left unnamed, taken out."""
    while True:
        match = Function.HEADER.search(text)
        function = Function(key, text, match)
        program = Program({})
        program.functions = {}
        final = last_dead(program, function, function.results + [RET] * (function.returns != "void"))
        edits = []
        for statement, name in final:
            if name.startswith("*") or not statement.braced:
                continue
            bounds = line_bounds(text, statement.start, statement.end)
            if bounds:
                edits.append(bounds)
        if not edits:
            break
        for first, last in sorted(set(edits), reverse=True):
            text = text[:first] + text[last:]
        counts["dead statements taken out"] += len(set(edits))
    return unnamed_locals(text, key)


def last_dead(program, function, results):
    """The assignments to a variable that nothing reads after them, on any pass of the loops around them."""
    found = {}

    class Last(Live):
        def simple(self, tokens, live, statement):
            if statement is not None:
                seen = found.setdefault(id(statement), [statement, None, False])
                words = [token.text for token in tokens]
                if len(words) > 1 and (words[-1] in ("++", "--") or words[0] in ("++", "--")):
                    name = self.variable(tokens[:-1] if words[-1] in ("++", "--") else tokens[1:])
                    if name is not None:
                        seen[1] = name
                        seen[2] |= name in live
                elif not is_declaration(tokens):
                    for index, word in enumerate(words):
                        if word in ASSIGN:
                            name = self.variable(tokens[:index])
                            if name is not None and self.pure(tokens[index + 1:]):
                                seen[1] = name
                                seen[2] |= name in live
                            break
            return Live.simple(self, tokens, live, statement)

    Last(program, function, program.ends(function, results)).run()
    escaped = {name for owner, name in program.escaped if owner == function.name}
    return [(statement, name) for statement, name, alive in found.values()
            if name is not None and not alive and name not in escaped]


def unnamed_locals(text, key):
    match = Function.HEADER.search(text)
    head, body = text[:match.end()], text[match.end():]
    lines = body.split("\n")
    index = 0
    while index < len(lines):
        found = re.match(r"(\t+)((?:const )?(?:struct \w+|uint\d+_t|int\d+_t|bool|video_\w+) )(\*?\w+(?: = [^,;(]*)?(?:, \*?\w+(?: = [^,;(]*)?)*);$",
                         lines[index])
        if found:
            rest = "\n".join(lines[:index] + lines[index + 1:])
            parts = found.group(3).split(", ")
            used = []
            for part in parts:
                name = re.match(r"\*?(\w+)", part).group(1)
                others = [other for other in parts if other is not part]
                if re.search(rf"(?<![\w.>]){name}\b", rest) or any(re.search(rf"\b{name}\b", o) for o in others):
                    used.append(part)
            if not used:
                del lines[index]
                if index < len(lines) and not lines[index].strip() and lines[index - 1].strip() in ("{", ""):
                    del lines[index]
                continue
            lines[index] = found.group(1) + found.group(2) + ", ".join(used) + ";"
        index += 1
    return head + "\n".join(lines)


def never_null(program):
    """(function, position) of the results that are either left alone or given an object, never NULL: the pointer
    itself is only written with one, or handed on to another such result, and what it comes in with is never
    read."""
    functions = program.functions
    found = {(name, index) for name, function in functions.items() for index in function.results
             if function.params[index].type.endswith("*")
             and "*" + function.params[index].name not in program.entry(function, set())}
    while True:
        lost = set()
        for name, index in found:
            function, param = functions[name], functions[name].params[index]
            body = function.text[function.match.end():]
            for use in re.finditer(rf"(?<![\w.>])(\*?){param.name}\b", body):
                line = body[body.rfind("\n", 0, use.start()) + 1:body.find("\n", use.start())].strip()
                if use[1]:    # (a read of what it wrote, or a write)
                    if not re.match(rf"\*{param.name} (?:[-+*/&|^]|<<|>>)?= ", line) \
                            or line.startswith(f"*{param.name} = ") and NOT_NULL.search(line):
                        continue
                call = re.fullmatch(r"(\w+)\(([^()]*)\);", line)
                if not use[1] and call and call[1] in functions:
                    arguments = [each.strip() for each in call[2].split(",")]
                    if arguments.count(param.name) == 1 and (call[1], arguments.index(param.name)) in found:
                        continue
                lost.add((name, index))
                break
        if not lost:
            return found
        found -= lost


# a block that marks "nothing written" by an object of its own, for a result that is never NULL
MARKED = re.compile(r"(\t+)\{\n\t+struct object unwritten;\n\t+struct object \*(\w+) = &unwritten;\n"
                    r"\t+((\w+)\(([^()\n]*)\);)\n\t+if \(\2 != &unwritten\)\n")


def unmarked(text, nullable, positions, always=()):
    """'text' with NULL for the mark where the call's result is never NULL. 'positions': by a callee's name as
    written now, the name it had and the place each argument had."""
    def one(match):
        indent, variable, call, callee = match[1], match[2], match[3], match[4]
        arguments = [each.strip() for each in match[5].split(",")]
        if callee not in positions or arguments.count("&" + variable) != 1 or variable in arguments:
            return match[0]
        name, places = positions[callee]
        result = name, places[arguments.index("&" + variable)]
        if result not in nullable and result not in always:
            return match[0]
        return f"{indent}{{\n{indent}\tstruct object *{variable} = NULL;\n{indent}\t{call}\n" \
               f"{indent}\tif ({variable} != NULL)\n"
    text = MARKED.sub(one, text)
    for callee, (name, places) in positions.items():    # (written on every path: no test)
        written = [at for at, index in enumerate(places) if (name, index) in always]
        for at in written:
            text = re.sub(rf"(?m)^(\t+struct object \*(\w+) = NULL;\n\t+{callee}\((?:[^,()\n]*, ){{{at}}}&\2\b[^\n]*\n)"
                          rf"\t+if \(\2 != NULL\)\n\t(\t+[^\n{{]*;\n)", r"\1\3", text)
    return text


UNWRITTEN = re.compile(r"(\t+)\{\n\t+struct object unwritten;\n\t+struct object \*(\w+) = &unwritten;\n"
                       r"\t+\2 = (\w+\((?:(?!\b\2\b)[^;\n])*\));\n\t+if \(\2 != &unwritten\)\n")


def rewrite(texts, header_text, fixed=(), frozen=(), facts=(), seconds=None, allocators=None):
    """Rewrites the C functions of 'texts' ({key: text}) and their prototypes in 'header_text'. 'fixed': names
    something besides a call of the C uses; 'frozen': callers whose text does not change. Returns the header
    and counts."""
    functions, counts, fixed = {}, Counter(), set(fixed)
    for key, text in texts.items():
        matches = list(Function.HEADER.finditer(text))
        if len(matches) != 1:    # (written in another form: what it calls stays as it is)
            fixed |= set(re.findall(r"\b(\w+)\(", text))
            continue
        function = Function(key, text, matches[0])
        functions[function.name] = function
    for name, function in functions.items():    # a function named without being called: as it is
        for index, token in enumerate(function.tokens):
            if token.kind == "name" and token.text in functions and function.tokens[index + 1].text != "(" \
                    and function.tokens[index - 1].text not in (".", "->") and token.text not in function.locals:
                fixed.add(token.text)
    program = Program(functions, facts, allocators or {})
    counts["rounds"] = program.solve()
    plan_of = plans(program, fixed, set(frozen), seconds or {})
    plan_of = {name: plan for name, plan in plan_of.items()
               if plan.gone or plan.unused or plan.void or plan.plain is not None}
    touched = {caller for caller, _, callee in program.sites if callee in plan_of} | set(plan_of)
    for name in touched - set(frozen):
        function = functions[name]
        text = rewrite_calls(program, function, plan_of, counts)
        plan = plan_of.get(name)
        extra = ""
        if plan is not None:
            old = re.compile(rf"^[^\n(=]*\b{name}\([^\n]*\);$", re.M)
            if plan.full is not None:
                extra, prototype = plain_version(function, plan)
                counts["functions with two versions"] += 1
            text = own_locals(text, function, plan, counts)
            match = Function.HEADER.search(text)
            lines = [text[match.start():match.end() - 2] + ";"]
            if plan.full is not None:
                lines.append(prototype)
            header_text, found = old.subn(lambda _: "\n".join(lines), header_text, count=1)
            if not found:
                raise SystemExit(f"RESULT_PARAMS: no prototype of {name} in game.h")
        text = tidy(text, function.key, counts)
        text = UNWRITTEN.sub(lambda m: f"{m[1]}{{\n{m[1]}\tstruct object *{m[2]} = {m[3]};\n"
                                       f"{m[1]}\tif ({m[2]} != NULL)\n", text)
        check_zeros(texts[function.key], text, name)
        if extra:
            text = text.rstrip("\n") + "\n\n" + extra
        texts[function.key] = text
    nullable, positions = never_null(program), {}
    for name, function in functions.items():
        places = {param.name: index for index, param in enumerate(function.params)}
        for written in (name, name + "_results", name + "_only", (seconds or {}).get(name, name)):
            if written != name and written in functions:
                continue
            found = re.search(rf"^[^\n(=]*\b{written}\(([^\n]*)\);$", header_text, re.M)
            if found:
                positions[written] = (name, [places.get(re.search(r"(\w+)\s*(?:\[\w*\])?$", each.strip())[1])
                                            for each in found[1].split(",")])
    always = {(name, index) for name, function in functions.items() for index in program.must[name]
              if "*" + function.params[index].name not in program.entry(function, set())}
    for key, text in texts.items():
        match = Function.HEADER.search(text)
        if match and match["name"] not in frozen:
            texts[key] = unmarked(text, nullable, positions, always)
            counts["marks of nothing written taken out"] += len(MARKED.findall(text)) - len(MARKED.findall(texts[key]))
    counts["results nothing reads"] = sum(len(f.results) - len(program.needed[n] - {RET}) for n, f in functions.items())
    counts["parameters by value taken out"] = sum(len(plan.unused) for plan in plan_of.values())
    counts["return values taken out"] = sum(plan.void for plan in plan_of.values())
    return header_text, counts


# a function's definition in a written file: its head, the brace at the margin and the body up to the closing one
WRITTEN = re.compile(r"^[A-Za-z][\w \t*]*?\b\w+\([^\n]*\)\n\{\n.*?^\}(?=\n|\Z)", re.M | re.S)


# a function game.h defines
INLINE = re.compile(r"^static inline [^\n(]*?\b(?P<name>\w+)\([^\n]*\)\n\{\n.*?^\}(?=\n|\Z)", re.M | re.S)


def check_inline(out_dir):
    """Fails where a call in a function of game.h does not hand its function the arguments it takes."""
    header = (out_dir / "game.h").read_text(encoding="ascii")
    plain = re.sub(r"/\*.*?\*/|//[^\n]*", "", header, flags=re.S)
    taken = {}
    for match in re.finditer(r"(?m)^[A-Za-z][\w \t*]*?\b(\w+)\(([^\n]*)\)(?:;|\n\{)", plain):
        listed = match[2].strip()
        taken[match[1]] = 0 if listed in ("", "void") else len(listed.split(","))
    wrong, calls = [], 0
    for match in INLINE.finditer(plain):
        body = match[0][match[0].index("\n{"):]
        for call in re.finditer(r"\b(\w+)\(", body):
            if call[1] not in taken:
                continue
            depth, given, at = 1, 0, call.end()
            while depth:
                depth += (body[at] in "([") - (body[at] in ")]")
                given += depth == 1 and body[at] == ","
                at += 1
            given += bool(body[call.end():at - 1].strip())
            calls += 1
            if given != taken[call[1]]:
                wrong.append(f"{match['name']}: {call[1]} takes {taken[call[1]]}, given {given}")
    if wrong:
        raise SystemExit("RESULT_PARAMS: game.h:\n  " + "\n  ".join(wrong))
    return calls


def base_of(name, seconds):
    """The function a name is one of the two of (symbols.txt's "second" lines, or _results and _only)."""
    firsts = {second: first for first, second in seconds.items()}
    return firsts.get(name) or re.sub(r"_(?:results|only)$", "", name)


class Written:
    """The functions of the .c files written under 'out_dir' (but the folders of 'keep'), as texts to rewrite, and
    game.h's text as their header. A static function's prototype stands in its own file: here it goes with game.h's,
    and the word 'static' is put aside. save() writes all back. With 'entries' ({name: entry}) a function and the
    plain versions that follow it (NAME_results, NAME, NAME_only) are one text under the entry."""

    def __init__(self, out_dir, keep=(), entries=None, seconds=None):
        self.seconds = seconds or {}
        self.header_path = out_dir / "game.h"
        self.header = self.header_path.read_text(encoding="ascii")
        self.files, self.texts, self.static = {}, {}, {}
        for path in sorted(out_dir.rglob("*.c")):
            if path.relative_to(out_dir).parts[0] in keep:
                continue
            source = path.read_text(encoding="ascii")
            comments = [match.span() for match in re.finditer(r"/\*.*?\*/", source, re.S)]
            found = [match for match in WRITTEN.finditer(source)
                     if not any(first <= match.start() < last for first, last in comments)]
            spans = []    # [first, last, key]
            for index, match in enumerate(found):
                key = path, index
                if entries is not None:
                    name = Function.HEADER.search(match[0])["name"]
                    if name == "BOARD_ORIGINAL":    # (BOARD_ORIGINAL(x)(...): x as the board's own code)
                        name = re.search(r"BOARD_ORIGINAL\((\w+)\)", match[0])[1]
                    base = base_of(name, self.seconds)
                    key = entries.get(base, entries.get(name, key))
                    if spans and spans[-1][2] == key:
                        spans[-1][1] = match.end()
                        continue
                spans.append([match.start(), match.end(), key])
            self.files[path] = source, spans
            for first, last, key in spans:
                text = source[first:last]
                for one in re.finditer(r"(?m)^static (?!inline)[^\n(]*?\b(\w+)\([^\n]*\)\n\{", text):
                    line = re.search(rf"(?m)^static [^\n(=]*\b{one[1]}\([^\n]*\);$", source)
                    self.static[one[1]] = path, line and line[0]
                    made = line[0] if line else one[0][:-2] + ";"
                    self.header += made[len("static "):] + "\n"
                self.texts[key] = re.sub(r"(?m)^static (?!inline)(?=[^\n(]*?\b\w+\([^\n]*\)\n\{)", "", text)

    def save(self):
        header_text, prototypes = self.header, {}    # file -> [(the line it had, the lines it has now)]
        for name, (path, line) in self.static.items():
            both = "|".join({name, name + "_results", name + "_only", self.seconds.get(name, name)})
            found = re.findall(rf"(?m)^[^\n(=]*\b(?:{both})\([^\n]*\);\n", header_text)
            for one in found:
                header_text = header_text.replace(one, "", 1)
            if line:
                prototypes.setdefault(path, []).append((line, "\n".join("static " + one.rstrip("\n") for one in found)))
            elif len(found) > 1:
                raise SystemExit(f"WRITTEN: {name}: a second static function and no prototype to declare it at")
        for key, text in self.texts.items():
            for match in reversed(list(Function.HEADER.finditer(text))):
                if base_of(match["name"], self.seconds) in self.static:
                    text = text[:match.start()] + "static " + text[match.start():]
            self.texts[key] = text
        self.header_path.write_text(header_text, encoding="ascii")
        for path, (source, spans) in self.files.items():
            parts, end = [], 0
            for first, last, key in spans:
                parts += [source[end:first], self.texts[key].rstrip("\n")]
                end = last
            written = "".join(parts) + source[end:]
            for line, lines in prototypes.get(path, ()):
                written = written.replace(line + "\n", lines + "\n", 1)
            if written != source:
                path.write_text(written, encoding="ascii")


def rewrite_written(out_dir, fixed=(), frozen=(), facts=(), keep=(), seconds=None, pointers=None, allocators=None,
                    hooks=None):
    """rewrite() over the written C (Written). 'hooks': the passes on the same texts before it and after
    result_forms (allocations.Hooks). Returns the counts."""
    from . import result_forms    # (it reads this module)
    written = Written(out_dir, keep, seconds=seconds)
    texts, header_text = written.texts, written.header
    # game.h's own functions (the twins NAME_by_address of data_cursors, which the callers left as they are call)
    # are callers like any other: what their callers read stays a result, and their calls follow the signatures.
    # Their own signature stays
    called = {Function.HEADER.search(text)["name"] for text in texts.values() if Function.HEADER.search(text)}
    inline = {}    # name -> its key in texts
    for match in reversed(list(INLINE.finditer(header_text))):
        if set(re.findall(r"\b(\w+)\(", match[0][match[0].index("\n{"):])) & called:
            inline[match["name"]] = key = ("game.h", match["name"])
            texts[key] = match[0][len("static inline "):]
            header_text = header_text[:match.start()] + f"\0{match['name']}\0" + header_text[match.end():]
    held, forms = set(fixed) | set(inline), Counter()
    result_forms.upper_halves(texts, held, frozen, forms)
    header_text = result_forms.given_by_caller(texts, header_text, held, frozen, facts, forms)
    if hooks:
        header_text = hooks.before(texts, header_text)
    header_text, counts = rewrite(texts, header_text, held, frozen, facts, seconds or {}, allocators)
    pieces = result_forms.split(texts)
    pointed = set()
    if pointers:
        for text in pieces.values():
            match = Function.HEADER.search(text)
            if match and re.fullmatch(pointers, match["name"]):
                pointed.add(match["name"])
    header_text = result_forms.returned(pieces, header_text, held, set(frozen) | pointed, facts, forms)
    result_forms.upper_halves(pieces, held, frozen, forms)
    for key, text in pieces.items():
        match = Function.HEADER.search(text)
        if match and match["name"] not in frozen and match["name"] not in inline:
            pieces[key] = result_forms.folded(text, key, forms)
            if pieces[key][:pieces[key].find("\n{")] != text[:text.find("\n{")]:    # (a parameter renamed)
                header_text = result_forms.set_prototype(header_text, match["name"], pieces[key])
    result_forms.join(pieces, texts)
    counts.update(forms)
    if hooks:    # (the allocations' forms and the strict types, on the finished signatures)
        header_text = hooks.after(texts, header_text)
    for name, key in inline.items():
        header_text = header_text.replace(f"\0{name}\0", "static inline " + texts.pop(key).rstrip("\n"))
    written.header = header_text
    written.save()
    return counts
