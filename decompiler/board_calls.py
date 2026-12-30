# license:BSD-3-Clause
# copyright-holders:Sebastian Toyos
"""
Name:        board_calls.py
Description: the last step over the C the decompiler has written: what the program does to its board's chips, as calls
             of what the game wants of them (a tile put, a layer scrolled, a sound sent), and what only the board needed
             gone
Version:     0.1.0
Created:     30-12-2026
Modified:    30-12-2026
Author:      Sebastian Toyos

The game's profile gives the table (BOARD_CALLS), a dictionary of

  statements   [(old, new, why)]: statements that follow one another, and what the C has in their place ("" nothing)
  expressions  [(old, new, why)]: an expression, wherever it is
  functions    {function: [(old, new, why)]}: the same for one function only, for what no rule should say of all of
               them. Each is there once (or as many times as a fourth value says)
  signatures   {function: (old, new)}: the parameters a function takes
  apart        the functions that only serve the board: they leave the program as they are
  tests        the functions that only try the board out (its memories, its ROMs, its switches), a game's own choice: they
               are apart too, their calls go, with what a call of one was put in, and so does a switch's case that did
               nothing else
  left         a regular expression of the names that must not be left
  gone         {variable: its address}: the work RAM's variables only the functions apart read (the program's writer
               takes them out of its structure and gives them to the functions apart)
  bus          the prototypes of what the functions apart reach the board with (the writer's too)

Old and new are C, read by c_text.py, where $name stands for any expression (the same one wherever it is repeated) and
$S_name; for any one statement. A statement that declares, in 'new', gives the function a variable. What is compared is
the tree: a number is its value, and parentheses say nothing.

What a rule takes out leaves others with nothing to do: the read of a register nothing looks at, a variable nothing
reads, a loop that only counted time. They go too. Three things stop the step: a rule that finds nothing, a variable
still read whose value a rule took away (by the definitions that reach each read, before and after), and a name of
'left' in what comes out.
"""
import copy
import re
from collections import Counter

from . import c_text
from . import copies
from .c_text import Expression
from .copies import bare, block_of, lines_of, number_of, said

HOLE = "HOLE_"
ANY_STATEMENT = HOLE + "S_"
LOOSE = {"binary", "ternary", "assign"}     # (what takes parentheses inside another operation)
READS = re.compile(r"io_read(?:8|16)$|mem_read(?:8|16)$")


class BoardCallError(Exception):
    pass


# ---- patterns ----

def statements_of(text):
    """The statements a rule writes, $name as the name HOLE_name"""
    text = re.sub(r"\$(\w+)", HOLE + r"\1", text)
    function, = c_text.parse("void rule(void)\n{\n" + text + "\n}\n")
    return function.body


def expression_of(text):
    return statements_of(text + ";")[0].expressions[0]


def hole(node):
    return node.value if node.kind == "name" and node.value.startswith(HOLE) else None


def same(pattern, node, holes):
    """True if 'node' is what 'pattern' says; 'holes' {hole: what it stands for} takes the new ones"""
    pattern, node = bare(pattern), bare(node)
    name = hole(pattern)
    if name is not None:
        if name in holes:
            return same(holes[name], node, {})
        holes[name] = node
        return True
    if pattern.kind != node.kind or len(pattern.parts) != len(node.parts):
        return False
    if pattern.kind == "number":
        return number_of(pattern) == number_of(node)
    return pattern.value == node.value and all(same(one, other, holes)
                                               for one, other in zip(pattern.parts, node.parts))


def same_statement(pattern, statement, holes):
    if pattern.kind == "expression" and (hole(pattern.expressions[0]) or "").startswith(ANY_STATEMENT):
        holes[hole(pattern.expressions[0])] = statement
        return True
    if (pattern.kind, pattern.value) != (statement.kind, statement.value) or pattern.kind == "declare":
        return False
    return len(pattern.expressions) == len(statement.expressions) \
        and all(same(one, other, holes) for one, other in zip(pattern.expressions, statement.expressions)) \
        and same_statements(pattern.body, statement.body, holes) \
        and same_statements(pattern.other, statement.other, holes)


def same_statements(patterns, statements, holes):
    return len(patterns) == len(statements) and all(same_statement(one, other, holes)
                                                    for one, other in zip(patterns, statements))


def filled(node, holes, tight=False):
    """The expression a rule writes, with what its holes stand for ('tight': inside another operation)"""
    if node.kind == "paren" and hole(node.parts[0]) is not None:
        return filled(node.parts[0], holes, True)
    name = hole(node)
    if name is not None:
        if name not in holes:
            raise BoardCallError(f"${name[len(HOLE):]}: a hole the old text does not have")
        value = copy.deepcopy(holes[name])
        return Expression("paren", None, [value], 0, 0) if tight and value.kind in LOOSE else value
    inside = node.kind in ("binary", "unary", "cast", "postfix", "member")
    return Expression(node.kind, node.value,
                      [filled(part, holes, inside or node.kind == "index" and not number)
                       for number, part in enumerate(node.parts)], 0, 0)


def filled_statement(pattern, holes):
    if pattern.kind == "expression" and (hole(pattern.expressions[0]) or "").startswith(ANY_STATEMENT):
        return holes[hole(pattern.expressions[0])]
    new = copy.copy(pattern)
    new.expressions = [filled(expression, holes) for expression in pattern.expressions]
    new.body = [filled_statement(inner, holes) for inner in pattern.body]
    new.other = [filled_statement(inner, holes) for inner in pattern.other]
    return new


class Rule:
    def __init__(self, old, new, why, times=None):
        self.old, self.text, self.why, self.times = old, new, why, times
        self.used = 0
        self.names = set(re.findall(r"(?<![$\w])[A-Za-z_]\w*", old))    # (a text without them all has no such place)
        self.patterns = statements_of(old) if old.rstrip().endswith((";", "}")) else None
        if self.patterns is None:
            self.expression, self.new = expression_of(old), expression_of(new)
            return
        made = statements_of(new)
        self.declares = [statement for statement in made if statement.kind == "declare"]
        self.new = [statement for statement in made if statement.kind != "declare"]


# ---- one function ----

class Locals(copies.Changes):
    """The function's plain variables, whatever pointers it has: those are followed by nothing here"""

    def look(self):
        self.variables = {name: copies.Variable(name, kind, True) for kind, stars, name, _, _ in self.function.params
                          if not stars}
        for statement in self.function.body:
            for name, stars, _ in statement.names if statement.kind == "declare" else ():
                if not stars and not statement.type.startswith(("struct", "const")):
                    self.variables[name] = copies.Variable(name, statement.type, False)
        self.way = copies.Way(self.function, self.variables)
        self.reached = copies.Reached(self.way)


def calls(node):
    return {part.parts[0].value for part in node.walk() if part.kind == "call" and part.parts[0].kind == "name"}


class Rewriting:
    def __init__(self, function):
        self.function, self.name = function, re.sub(r"^\w+\((\w+)\)$", r"\1", function.name)
        self.replaced = {}          # id of a statement a rule took -> the variables what is in its place sets
        self.kept = []              # (those statements, so that no other takes their id)
        self.count = Counter()

    def apply(self, rule):
        """How many times the rule is there; each is rewritten"""
        found = self.in_expressions(rule) if rule.patterns is None else self.in_statements(self.function.body, rule)
        rule.used += found
        return found

    # -- expressions --

    def in_expressions(self, rule):
        found = 0

        def visit(node):
            nonlocal found
            node.parts = [visit(part) for part in node.parts]
            holes = {}
            if node.kind != "paren" and same(rule.expression, node, holes):
                found += 1
                return filled(rule.new, holes)
            return node
        for statement in self.function.body:
            for inner in statement.walk():
                if inner.kind == "for" and inner.other:
                    inner.other[0].expressions = [visit(node) for node in inner.other[0].expressions]
                if inner.kind != "declare":
                    inner.expressions = [visit(node) for node in inner.expressions]
        return found

    # -- statements --

    def in_statements(self, statements, rule):
        """Rewrites the rule in a list of statements that follow one another, and in what they have inside"""
        found, at, length = 0, 0, len(rule.patterns)
        while at < len(statements):
            holes = {}
            if same_statements(rule.patterns, statements[at:at + length], holes):
                old = statements[at:at + length]
                new = [filled_statement(statement, holes) for statement in rule.new]
                stay = {id(inner) for value in holes.values() if isinstance(value, c_text.Statement)
                        for inner in value.walk()}
                sets = {node.parts[0].value for statement in new for inner in statement.walk()
                        if id(inner) not in stay for expression in inner.expressions for node in expression.walk()
                        if (node.kind == "assign" or node.kind == "unary" and node.value == "&")
                        and node.parts[0].kind == "name"}
                for statement in old:
                    for inner in statement.walk():
                        if id(inner) not in stay:
                            self.replaced[id(inner)] = sets
                            self.kept.append(inner)
                statements[at:at + length] = new
                at += len(new)
                found += 1
                for declare in rule.declares:
                    self.declare(declare)
                continue
            statement = statements[at]
            if statement.kind == "for":
                found += self.in_lone(statement, "body", rule)
            elif statement.kind in ("block", "switch"):
                found += self.in_statements(statement.body, rule)
            else:
                found += self.in_lone(statement, "body", rule) + self.in_lone(statement, "other", rule)
            at += 1
        return found

    def in_lone(self, statement, part, rule):
        """The same in the body of an if or of a loop, which is one statement: a block where the rule leaves others"""
        body = getattr(statement, part)
        found = self.in_statements(body, rule)
        if found and len(body) != 1:
            setattr(statement, part, [block_of(body)])
        return found

    def declare(self, declaration):
        first = next((statement for statement in self.function.body
                      if statement.kind == "declare" and statement.type == declaration.type), None)
        have = {name: statement.type for statement in self.function.body if statement.kind == "declare"
                for name, _, _ in statement.names}
        for name, _, _ in declaration.names:
            if have.get(name, declaration.type) != declaration.type:
                raise BoardCallError(f"{self.name}: has a {name} of its own, {have[name]}, not {declaration.type}")
        names = [one for one in declaration.names if one[0] not in have]
        if first is None:
            self.function.body.insert(0, copy.deepcopy(declaration))
        else:
            first.names = first.names + names
            first.expressions = [value for _, _, value in first.names if value is not None]

    # -- the tests --

    def without_tests(self, tests):
        """Takes out the calls of the tests, and the cases of a switch left with nothing"""
        def called(statement):
            if statement.kind != "expression":
                return False
            node = bare(statement.expressions[0])
            if node.kind == "assign" and node.value == "=" and node.parts[0].kind == "name":
                node = bare(node.parts[1])
            return node.kind == "call" and node.parts[0].kind == "name" and node.parts[0].value in tests

        def clean(statements, last):
            kept = []
            for statement in statements:
                if called(statement):
                    # (a variable it was put in, or was given to it to fill, keeps what it had)
                    self.replaced[id(statement)] = {part.parts[0].value for part in statement.expressions[0].walk()
                                                    if part.kind in ("assign", "unary") and part.value in ("=", "&")
                                                    and part.parts[0].kind == "name"}
                    self.kept.append(statement)
                    self.count["tests"] += 1
                    continue
                ends = last and statement is statements[-1]
                if statement.kind == "switch":
                    self.empty_cases(statement, clean, ends)
                else:
                    statement.body = clean(statement.body, ends and statement.kind == "block")
                    statement.other = clean(statement.other, False)
                kept.append(statement)
            return kept
        self.function.body = clean(self.function.body, True)
        for statement in self.function.body:
            for inner in statement.walk():
                if any(calls(node) & tests for node in inner.expressions):
                    raise BoardCallError(f"{self.name}: a test's answer is used")
                if inner.kind in ("if", "while", "do", "for") and not inner.body:
                    inner.body = [block_of([])]

    def empty_cases(self, switch, clean, last):
        """A switch without the tests' calls: a case they leave with its break alone (or its return, where nothing
        follows the switch) is not one any more, unless there is a default to go to"""
        block = switch.body[0] if len(switch.body) == 1 and switch.body[0].kind == "block" else None
        if block is None:
            raise BoardCallError(f"{self.name}: a switch of one statement")
        before = [id(statement) for statement in block.body]
        had = list(block.body)
        block.body = clean(block.body, False)
        if len(block.body) == len(before) or any(one.kind == "case" and not one.expressions for one in had):
            return
        gone = {id(statement) for statement in had} - {id(statement) for statement in block.body}
        kept, group = [], []

        def close():
            labels = [one for one in group if one.kind == "case"]
            rest = [one for one in group if one.kind != "case"]
            idle = len(rest) == 1 and (rest[0].kind == "jump" and rest[0].value == "break"
                                       or last and rest[0].kind == "return" and not rest[0].expressions)
            if labels and idle and touched[0]:
                self.count["cases"] += len(labels)
            else:
                kept.extend(group)
        touched = [False]
        for statement in had:
            if statement.kind == "case" and group and group[-1].kind != "case":
                close()
                group, touched[0] = [], False
            if id(statement) in gone:
                touched[0] = True
            else:
                group.append(statement)
        close()
        block.body = kept

    # -- what the rules leave --

    def unset(self, look):
        """The variables some read of which the declaration's 0 reaches"""
        found = set()
        for number, (atom, place) in enumerate(look.reached.definitions):
            if atom.statement is not None and atom.statement.kind == "declare" and look.reached.uses.get(number):
                found.add(atom.events[place][1])
        return found

    def check(self, before, unset_before):
        """No variable is read where a rule took away the value it had there"""
        now = {id(inner): inner for statement in self.function.body for inner in statement.walk()}
        for number, (atom, place) in enumerate(before.reached.definitions):
            statement, name = atom.statement, atom.events[place][1]
            if statement is None or id(statement) in now or name in self.replaced.get(id(statement), ()):
                continue
            for use, _ in before.reached.uses.get(number, ()):
                left = now.get(id(use.statement))
                if left is not None and any(copies.mentions(node, name) for node in left.expressions):
                    raise BoardCallError(f"{self.name}: {name} is read where the rules took its value away")
        after = Locals(self.function)
        after.look()
        lost = self.unset(after) - unset_before - {name for name, variable in after.variables.items() if variable.param}
        if lost:
            raise BoardCallError(f"{self.name}: read and set by nothing now: {', '.join(sorted(lost))}")

    def tidy(self):
        """What the rules left with nothing to do, gone"""
        while True:
            look = Locals(self.function)
            look.look()
            before = len(look.gone)
            self.unread(look)
            self.idle(look, self.function.body)
            self.overwritten(look, self.function.body)
            done = len(look.gone) > before
            look.tidy()
            self.function.body = look.function.body
            if not done:
                return

    def unread(self, look):
        """A value nothing reads, worked out from variables or read from a register"""
        for number, (atom, _) in enumerate(look.reached.definitions):
            pair = look.assignment(atom)
            if pair is None or look.reached.uses.get(number) or atom.index not in look.reached.live:
                continue
            value = bare(pair[1])
            read = value.kind == "call" and value.parts[0].kind == "name" and READS.match(value.parts[0].value) \
                and all(part.kind in ("name", "number") for part in value.parts[1:])
            if read or look.plain(value):
                look.gone.add(id(atom.statement))
                self.count["unread"] += 1

    def idle(self, look, statements):
        """A loop that only counts, whose count nothing reads after it: the time it took"""
        for statement in statements:
            if statement.kind in ("do", "while") and self.only_counts(look, statement):
                inside = {id(inner) for inner in statement.walk()}
                numbers = [number for number, (atom, _) in enumerate(look.reached.definitions)
                           if atom.statement is not None and id(atom.statement) in inside]
                if all(id(use.statement) in inside for number in numbers
                       for use, _ in look.reached.uses.get(number, ())):
                    look.gone.add(id(statement))
                    self.count["idle"] += 1
                    continue
            self.idle(look, statement.body)
            self.idle(look, statement.other)

    def only_counts(self, look, loop):
        steps = 0
        for inner in loop.walk():
            if inner.kind == "block":
                continue
            if inner.kind in ("do", "while"):
                if not look.plain(inner.expressions[0]) or not any(node.kind == "name" and node.value in look.variables
                                                                   for node in inner.expressions[0].walk()):
                    return False
                continue
            if inner.kind != "expression":
                return False
            node = inner.expressions[0]
            if node.kind not in ("assign", "postfix") or node.parts[0].kind != "name" \
                    or node.parts[0].value not in look.variables \
                    or node.kind == "assign" and not look.plain(node.parts[1]):
                return False
            steps += 1
        return bool(steps)

    def overwritten(self, look, statements):
        """"leftover_y = 1u; leftover_y = 1u;", which what was between them leaves behind"""
        for one, other in zip(statements, statements[1:]):
            pair = [statement.expressions[0] for statement in (one, other) if statement.kind == "expression"]
            if len(pair) == 2 and all(node.kind == "assign" and node.value == "=" and node.parts[0].kind == "name"
                                      for node in pair) \
                    and pair[0].parts[0].value == pair[1].parts[0].value and look.plain(pair[0].parts[1]) \
                    and not copies.mentions(pair[1].parts[1], pair[0].parts[0].value) \
                    and not calls(pair[1].parts[1]):
                look.gone.add(id(one))
                self.count["overwritten"] += 1
        for statement in statements:
            self.overwritten(look, statement.body)
            self.overwritten(look, statement.other)


# ---- the program ----

DEFINITION = re.compile(r"^[A-Za-z_][^\n;{}]*?(\w+)\)?\(([^\n;{}()]*)\)\n\{\n", re.M)


def name_of(text):
    """The name of the function a text defines"""
    found = DEFINITION.search(text)
    if found is None:
        raise BoardCallError(f"no function in {text[:60]!r}")
    return re.sub(r"^\w+\(", "", found[1])


class Table:
    """The profile's table, read"""

    def __init__(self, table):
        self.statements = [Rule(*rule) for rule in table.get("statements", ())]
        self.expressions = [Rule(*rule) for rule in table.get("expressions", ())]
        self.functions = {name: [Rule(*rule) for rule in rules] for name, rules in table.get("functions", {}).items()}
        self.signatures = dict(table.get("signatures", {}))
        self.tests = set(table.get("tests", ()))
        self.apart = set(table.get("apart", ())) | self.tests
        self.left = re.compile(table["left"]) if table.get("left") else None
        self.count = Counter()

    def function_text(self, text):
        """The C of a function with the rules applied"""
        name = name_of(text)
        if name in self.signatures:
            old, new = self.signatures[name]
            if text.count(old + "\n{") != 1:
                raise BoardCallError(f"{name}: does not take {old}")
            text = text.replace(old + "\n{", new + "\n{")
        own = self.functions.get(name, ())
        words = set(re.findall(r"[A-Za-z_]\w*", text))
        shared = [rule for rule in self.statements + self.expressions if rule.names <= words]
        written = set().union(*(re.findall(r"[A-Za-z_]\w*", rule.text) for rule in own))
        tested = self.tests & (words | written)     # (a rule may say that a call is a test's)
        if not own and not shared and not tested:
            return text
        found = copies.BODY.search(text)
        base = text.rfind("\n", 0, found.start() - 1) + 1
        function, = c_text.parse(text[base:found.end()])
        ending = "\n" if found.group().endswith("\n") else ""
        written = "{\n" + "\n".join(lines_of(function.body, 1)) + "\n}" + ending
        rewriting = Rewriting(function)
        before = Locals(function)
        try:
            before.look()
            unset = rewriting.unset(before)
        except copies.Unreadable as problem:
            before, reason = None, str(problem)
        done = 0
        for rule in own:
            times = rewriting.apply(rule)
            if times != (rule.times or 1):
                raise BoardCallError(f"{name}: {times} times, not {rule.times or 1}, what its rule says: {rule.old!r}")
            done += times
        for rule in shared:
            done += rewriting.apply(rule)
        if tested:
            rewriting.without_tests(tested)
            done += rewriting.count["tests"]
        if not done:
            return text
        if function.body and written != found.group():
            raise BoardCallError(f"{name}: not written back as it was")
        if before is None:
            # (what the way through it cannot be told for keeps its variables: only calls changed in it)
            if rewriting.replaced:
                raise BoardCallError(f"{name}: {reason}")
        else:
            rewriting.check(before, unset)
            rewriting.tidy()
        self.count.update(rewriting.count)
        self.count["functions"] += 1
        names = {one for statement in function.body if statement.kind == "declare" for one, _, _ in statement.names}
        clash = sorted(names & {called for statement in function.body for inner in statement.walk()
                                for node in inner.expressions for called in calls(node)})
        if clash:
            raise BoardCallError(f"{name}: a variable named as a function it calls: {', '.join(clash)}")
        lines = "".join(line + "\n" for line in lines_of(function.body, 1))
        return text[:found.start()] + "{\n" + lines + "}" + ending + text[found.end():]

    def unused(self):
        rules = self.statements + self.expressions
        return [rule.old for rule in rules if not rule.used]


def board_texts(texts, prototypes, table, report=print):
    """(the program's {key: C of a function} without its board, its prototypes, the functions apart {key: C}, their
    prototypes). 'table': the profile's BOARD_CALLS"""
    rules = Table(table)
    done, apart, problems = {}, {}, []
    names = {key: name_of(text) for key, text in texts.items()}
    missing = sorted((set(rules.functions) | set(rules.signatures) | rules.apart) - set(names.values()))
    if missing:
        raise SystemExit("BOARD_CALLS: no function named " + ", ".join(missing))
    for key, text in texts.items():
        if names[key] in rules.apart:
            apart[key] = re.sub(r"\b[A-Z]+_ORIGINAL\((\w+)\)", r"\1", text)
            continue
        try:
            done[key] = rules.function_text(text)
        except (BoardCallError, copies.Unreadable) as problem:
            problems.append(str(problem))
            done[key] = text
    if rules.left is not None:
        for key, text in done.items():
            code = re.sub(r"/\*.*?\*/", "", text, flags=re.S)
            left = sorted({found.group() for found in rules.left.finditer(code)})
            if left:
                problems.append(f"{names[key]}: left of the board: {', '.join(left)}")
    problems += [f"a rule nothing uses: {old!r}" for old in rules.unused()]
    if problems:
        raise SystemExit("BOARD_CALLS:\n  " + "\n  ".join(problems))
    kept, own = split_prototypes(prototypes, rules)
    report(f"board:      {rules.count['functions']} functions without it, "
           f"{sum(rule.used for rule in rules.statements + rules.expressions)} places by the rules of all and "
           f"{sum(rule.used for some in rules.functions.values() for rule in some)} by a function's own, "
           f"{rules.count['unread']} values nothing reads and {rules.count['idle']} waits gone, {len(apart)} "
           "functions apart" + (f", {len(rules.tests)} of them tests ({rules.count['tests']} calls and "
                                f"{rules.count['cases']} cases of a switch gone)" if rules.tests else ""))
    return done, kept, apart, own


def split_prototypes(prototypes, rules):
    """The prototypes (lines, or lines of several) of the program and of the functions apart"""
    kept, own = [], []
    for line in prototypes:
        left = []
        for one in line.split("\n"):
            found = re.search(r"(\w+)\)?\([^()]*\);$", one)
            name = found[1] if found else None
            if name in rules.apart:
                if "_ORIGINAL(" not in one:
                    own.append(one)
                continue
            if name in rules.signatures:
                old, new = rules.signatures[name]
                if one != old + ";":
                    raise SystemExit(f"BOARD_CALLS: {name}'s prototype is {one}")
                one = new + ";"
            left.append(one)
        if left:
            kept.append("\n".join(left))
    return kept, own
