# license:BSD-3-Clause
# copyright-holders:Sebastian Toyos
"""
Name:        leftovers.py
Description: what is left in the C of the halves and the pointers a CPU's registers make of its values, gone: the very
             last step over the C the decompiler has written
Version:     0.1.0
Created:     30-12-2026
Modified:    30-12-2026
Author:      Sebastian Toyos

A game's profile turns it on (LEFTOVERS, a dictionary; {} for the rules that need nothing said). Each works on a
function's C as c_text.py reads it, and only where the function itself shows it holds:

  - whole()      "low = (uint8_t)word; place = (word & ~0xFFu) | low;": both halves are the word's, which is "place =
                 word;"; with the low one masked, "(word & ~0xFFu) | (low & 0xC0u)", it is "word & 0xFFC0u". The same
                 of "(high << 8) | low" where high is "(uint8_t)(word >> 8)".
  - stepped()    "timer = (timer & 0xFFu) | ((wait - 1u & 0xFFu) << 8);" where wait is timer's high byte: "timer -= 0x100u;".
  - low_bytes()  a word a routine hands back of which every caller reads the low byte alone (the profile's "low bytes",
                 {function: parameter}; the step looks at every call, and stops if one reads more): the routine hands back
                 the byte, and what it worked out for the other half goes.
  - unchanged()  "*p_object = object;" where object is what *p_object held, and nothing has written there since.
  - returned()   the one plain result of a routine that writes it back before several returns, "*p_found = 1u; return;",
                 is what the routine returns, "return 1u;", where every call is a statement and nothing reads what the
                 caller had in it.
  - "functions" and "expressions" of the profile's table: rules as board_calls.py's, for what only the game's data or what
                 a routine is for can tell; each says why.

Two halves joined leave a plain copy where they were a sum: copies.py goes over those functions once more.
"""
import copy
import re
from collections import Counter

from . import c_text, copies
from .board_calls import BoardCallError, Locals, Rewriting, Rule, name_of
from .c_text import Expression, Statement
from .copies import bare, lines_of, mentions, number_of, said

WORD, BYTE = "uint16_t", "uint8_t"


class LeftoverError(Exception):
    pass


def name_in(node):
    node = bare(node)
    return node.value if node.kind == "name" else None


def cast_of(node, kind):
    """What a cast to 'kind' converts, or None"""
    node = bare(node)
    return node.parts[0] if node.kind == "cast" and node.value == kind else None


def pointed(node):
    """The name of the pointer "*p" reads, or None"""
    node = bare(node)
    return name_in(node.parts[0]) if node.kind == "unary" and node.value == "*" else None


def high_half(node):
    """What "(x & ~0xFFu)" keeps the high part of, or None"""
    node = bare(node)
    if node.kind == "binary" and node.value == "&":
        mask = bare(node.parts[1])
        if mask.kind == "unary" and mask.value == "~" and number_of(mask.parts[0]) == 0xFF:
            return node.parts[0]
    return None


def number(value):
    return Expression("number", f"0x{value:X}u" if value > 9 else f"{value}u", [], 0, 0)


class Copied(Locals):
    """copies.py's step for one plain variable set to another, whatever pointers the function has"""

    def assignment(self, atom):
        pair = super().assignment(atom)
        return pair if pair is not None and name_in(pair[1]) in self.variables else None

    def run(self):
        while True:
            self.look()
            if not self.propagate():
                return self.count
            self.tidy()


class Unit:
    """One function: its text around its body, and the body as c_text.py reads it"""

    def __init__(self, text):
        self.name = name_of(text)
        found = copies.BODY.search(text)
        base = text.rfind("\n", 0, found.start() - 1) + 1
        self.head, self.tail = text[:found.start()], text[found.end():]
        self.ending = "\n" if found.group().endswith("\n") else ""
        self.function, = c_text.parse(text[base:found.end()])
        self.same = "{\n" + "\n".join(lines_of(self.function.body, 1)) + "\n}" + self.ending == found.group()
        self.changed = False

    def text(self):
        return self.head + "{\n" + "".join(line + "\n" for line in lines_of(self.function.body, 1)) + "}" + self.ending \
            + self.tail

    def statements(self):
        for statement in self.function.body:
            yield from statement.walk()

    def look(self):
        look = Locals(self.function)
        look.look()
        return look

    def tidy(self, gone=()):
        """The statements of 'gone' out, and what that leaves with nothing to do"""
        look = self.look()
        look.gone |= set(gone)
        look.tidy()
        self.function.body = look.function.body
        Rewriting(self.function).tidy()
        self.changed = True

    def set_head(self, old, new):
        if self.head.count(old) != 1:
            raise LeftoverError(f"{self.name}: its head is not as expected: {old}")
        self.head = self.head.replace(old, new)


# ---- the halves of one value ----

def reaching(look):
    """{(atom, place) of a use: the definitions that reach it}"""
    found = {}
    for definition, uses in look.reached.uses.items():
        for atom, place in uses:
            found.setdefault((atom.index, place), set()).add(definition)
    return found


def whole(unit):
    look = unit.look()
    reached = reaching(look)
    at_node = {}
    defined = {}                         # definition -> {variable read there: the definitions that reach it}
    for atom in look.way.atoms:
        for place, event in enumerate(atom.events):
            if event[0] == "use":
                at_node[id(event[2].node)] = (atom, place, event[1])
    for spot, (atom, _) in enumerate(look.reached.definitions):
        defined[spot] = {event[1]: reached.get((atom.index, place), set())
                         for place, event in enumerate(atom.events) if event[0] == "use"}
    count, made = 0, []

    def only(node):
        """The one definition the variable read at 'node' has there, or None"""
        if id(node) not in at_node:
            return None
        atom, place, _ = at_node[id(node)]
        spots = reached.get((atom.index, place), set())
        return next(iter(spots)) if len(spots) == 1 else None

    def low_of(node, word):
        """The mask of 'word's low byte 'node' is, or None ('word': the node of a variable)"""
        node = bare(node)
        if node.kind == "binary" and node.value == "&" and number_of(node.parts[1]) is not None:
            inside = low_of(node.parts[0], word)
            return None if inside is None else inside & number_of(node.parts[1])
        inner = cast_of(node, BYTE)
        if inner is not None:
            return 0xFF if name_in(inner) == word.value and only(bare(inner)) == only(word) else None
        if node.kind == "name" and node.value == word.value:
            return 0xFFFF if only(node) is not None and only(node) == only(word) else None
        if node.kind != "name" or node.value not in look.variables or look.variables[node.value].type != BYTE:
            return None
        spot, now = only(node), only(word)
        if spot is None or now is None:
            return None
        pair = look.assignment(look.reached.definitions[spot][0])
        if pair is None or name_in(cast_of(pair[1], BYTE) or pair[1]) != word.value or cast_of(pair[1], BYTE) is None:
            return None
        return 0xFF if defined[spot].get(word.value) == {now} else None

    def shifted(node):
        """The word (a node that stands for it where 'node' is) of which "(high << 8)" is the high byte, or None"""
        node = bare(node)
        if node.kind != "binary" or node.value != "<<" or number_of(node.parts[1]) != 8:
            return None
        high = bare(node.parts[0])
        if high.kind != "name" or high.value not in look.variables or look.variables[high.value].type != BYTE:
            return None
        spot = only(high)
        pair = look.assignment(look.reached.definitions[spot][0]) if spot is not None else None
        value = bare(cast_of(pair[1], BYTE) or pair[1]) if pair is not None else None
        if value is None or value.kind != "binary" or value.value != ">>" or number_of(value.parts[1]) != 8 \
                or name_in(value.parts[0]) not in look.variables:
            return None
        name = name_in(value.parts[0])
        if look.variables[name].type != WORD:
            return None
        return name, defined[spot].get(name)

    def low_beside(node, name, spots):
        """The mask of the low byte of 'name', as the definitions 'spots' left it, that 'node' is, or None"""
        node = bare(node)
        if node.kind == "binary" and node.value == "&" and number_of(node.parts[1]) is not None:
            if name_in(node.parts[0]) == name:
                now = only(bare(node.parts[0]))
                mask = number_of(node.parts[1])
                return mask if now is not None and spots == {now} and mask <= 0xFF else None
            inside = low_beside(node.parts[0], name, spots)
            return None if inside is None else inside & number_of(node.parts[1])
        inner = cast_of(node, BYTE)
        if inner is not None:
            now = only(bare(inner)) if name_in(inner) == name else None
            return 0xFF if now is not None and spots == {now} else None
        if node.kind != "name" or node.value not in look.variables or look.variables[node.value].type != BYTE:
            return None
        spot = only(node)
        pair = look.assignment(look.reached.definitions[spot][0]) if spot is not None else None
        if pair is None or name_in(cast_of(pair[1], BYTE) or pair[1]) != name \
                or spots is None or len(spots) != 1 or defined[spot].get(name) != spots:
            return None
        return 0xFF

    def still(node, name, spots):
        """True if 'name' holds at 'node's place what the definitions 'spots' left in it"""
        found = next((at_node[id(part)] for part in node.walk() if id(part) in at_node), None)
        if found is None or spots is None or len(spots) != 1:
            return False
        atom, place, _ = found
        if any(event[0] != "use" and event[1] == name for event in atom.events[:place]):
            return False
        return look.reached.states[atom.index] & look.reached.masks[name] == 1 << next(iter(spots))

    def visit(node):
        nonlocal count
        if node.kind == "binary" and node.value == "|":
            for high, low in (node.parts, node.parts[::-1]):
                found = shifted(high)
                mask = low_beside(low, *found) if found is not None else None
                if mask is not None and still(node, *found):
                    count += 1
                    new = Expression("name", found[0], [], 0, 0)
                    made.append(new)
                    return new if mask & 0xFF == 0xFF else Expression("binary", "&", [new, number(0xFF00 | mask)], 0, 0)
        node.parts = [visit(part) for part in node.parts]
        if node.kind == "paren" and node.parts[0].kind == "name" and any(node.parts[0] is one for one in made):
            return node.parts[0]
        if node.kind != "binary" or node.value != "|":
            return node
        for high, low in (node.parts, node.parts[::-1]):
            word = high_half(high)
            word = bare(word) if word is not None else None
            if word is None or word.kind != "name" or word.value not in look.variables \
                    or look.variables[word.value].type != WORD:
                continue
            mask = low_of(low, word)
            if mask is None:
                continue
            count += 1
            new = Expression("name", word.value, [], 0, 0)
            made.append(new)
            return new if mask & 0xFF == 0xFF else Expression("binary", "&", [new, number(0xFF00 | mask)], 0, 0)
        return node
    for statement in unit.statements():
        if statement.kind != "declare":
            statement.expressions = [visit(node) for node in statement.expressions]
    if count:                            # ("value = value;", where the halves were the variable's own)
        unit.tidy([id(statement) for statement in unit.statements() if statement.kind == "expression"
                   and statement.expressions[0].kind == "assign" and statement.expressions[0].value == "="
                   and name_in(statement.expressions[0].parts[0]) is not None
                   and name_in(statement.expressions[0].parts[0]) == name_in(statement.expressions[0].parts[1])])
    return count


# ---- a step of the high half ----

def byte_of(node):
    """'node' without what keeps the low byte of it, "(uint8_t)x" or "x & 0xFFu"; and whether there was any"""
    node, cut = bare(node), False
    while True:
        if node.kind == "binary" and node.value == "&" and number_of(node.parts[1]) == 0xFF:
            node = bare(node.parts[0])
        elif cast_of(node, BYTE) is not None:
            node = bare(cast_of(node, BYTE))
        else:
            return node, cut
        cut = True


def quiet(node):
    """True for what can be read twice: a name, a field, a place of an array, with no call that does anything"""
    return all(part.kind != "assign" and not (part.kind in ("unary", "postfix") and part.value in ("++", "--"))
               and not (part.kind == "call" and said(part.parts[0]).upper() != said(part.parts[0]))
               for part in node.walk())


def high_of(node, word, before):
    """True if 'node' is the high byte of 'word': "word >> 8", or a byte the statement before keeps it in"""
    node, _ = byte_of(node)
    if node.kind == "name" and before is not None and before.kind == "expression":
        kept = before.expressions[0]
        if kept.kind == "assign" and kept.value == "=" and name_in(kept.parts[0]) == node.value \
                and not mentions(word, node.value):
            node, _ = byte_of(kept.parts[1])
    return node.kind == "binary" and node.value == ">>" and number_of(node.parts[1]) == 8 \
        and said(bare(node.parts[0])) == said(word)


def stepped(unit):
    """"timer = (timer & 0xFFu) | ((wait - 1u & 0xFFu) << 8);" with "wait = (uint8_t)(timer >> 8);" just before is "timer
    -= 0x100u;": the original steps a byte, and the other half stays"""
    words = {name for statement in unit.function.body if statement.kind == "declare" and statement.type == WORD
             for name, stars, _ in statement.names if not stars}
    words |= {name for kind, stars, name, _, _ in unit.function.params if kind == WORD and not stars}
    count = 0

    def visit(statements):
        nonlocal count
        for at, statement in enumerate(statements):
            visit(statement.body)
            visit(statement.other)
            node = statement.expressions[0] if statement.kind == "expression" else None
            if node is None or node.kind != "assign" or node.value != "=":
                continue
            value = bare(node.parts[1])
            if value.kind != "binary" or value.value != "|":
                continue
            for low, high in (value.parts, value.parts[::-1]):
                low, high = bare(low), bare(high)
                if low.kind != "binary" or low.value != "&" or number_of(low.parts[1]) != 0xFF \
                        or high.kind != "binary" or high.value != "<<" or number_of(high.parts[1]) != 8:
                    continue
                word = bare(low.parts[0])
                step, cut = byte_of(high.parts[0])
                by = number_of(step.parts[1]) if step.kind == "binary" and step.value in ("+", "-") else None
                same = said(node.parts[0]) == said(word)
                if not cut or by is None or not 0 < by <= 0xFF or not quiet(word) \
                        or not high_of(step.parts[0], word, statements[at - 1] if at else None) \
                        or not (same or name_in(node.parts[0]) in words and name_in(word) in words) \
                        or name_in(word) is not None and name_in(word) not in words:
                    continue
                by = Expression("number", f"0x{by << 8:X}u", [], 0, 0)
                node.value = step.value + "=" if same else "="
                node.parts[1] = by if same else Expression("binary", step.value, [word, by], 0, 0)
                count += 1
                break
    visit(unit.function.body)
    if count:
        unit.tidy()
    return count


# ---- the low byte of a word handed back ----

def reads_low(slot, unit, low):
    """True if the use of a word at 'slot' takes its low byte alone; 'low': {the unit's words that are a byte now}"""
    node = slot.node
    for outer in reversed(slot.path):
        if isinstance(outer, Statement):
            return False
        if outer.kind == "cast":
            return outer.value == BYTE
        if outer.kind == "binary" and outer.value == "&":
            other = outer.parts[1] if outer.parts[0] is node else outer.parts[0]
            if number_of(other) is not None and number_of(other) <= 0xFF:
                return True
        elif outer.kind == "assign":
            left = outer.parts[0]
            return outer.parts[1] is node and outer.value == "=" and (name_in(left) or f"*{pointed(left)}") in low
        elif not (outer.kind == "paren" or outer.kind == "binary" and outer.value in ("+", "-", "|", "^")
                  or outer.kind == "unary" and outer.value in ("~", "-")
                  or outer.kind == "binary" and outer.value == "<<" and outer.parts[0] is node):
            return False
        node = outer
    return False


def wide(node, byte):
    """The words ("name", "*pointer") of which an expression reads the high byte; 'byte': only its low byte is wanted"""
    node = bare(node)
    if node.kind in ("name", "number", "text"):
        return set() if byte or node.kind != "name" else {node.value}
    if pointed(node):
        return set() if byte else {f"*{pointed(node)}"}
    if node.kind == "cast":
        return wide(node.parts[0], node.value == BYTE or byte and node.value.startswith("uint"))
    if node.kind == "unary" and node.value in ("~", "-"):
        return wide(node.parts[0], byte)
    if node.kind == "binary" and node.value in ("&", "|", "^", "+", "-"):
        if node.value == "&":
            if byte and high_half(node) is not None:
                return set()
            masks = [number_of(part) for part in node.parts]
            byte = byte or any(mask is not None and mask <= 0xFF for mask in masks)
        return wide(node.parts[0], byte) | wide(node.parts[1], byte)
    if node.kind == "binary" and node.value == "<<" and byte:
        return set() if (number_of(node.parts[1]) or 0) >= 8 else wide(node.parts[0], True) | wide(node.parts[1], False)
    if node.kind == "ternary":
        return wide(node.parts[0], False) | wide(node.parts[1], byte) | wide(node.parts[2], byte)
    return set().union(*(wide(part, False) for part in node.parts)) if node.parts else set()


def target_of(node):
    """What a plain assignment writes, "name" or "*pointer", or None"""
    if node.kind != "assign":
        return None
    return name_in(node.parts[0]) or (f"*{pointed(node.parts[0])}" if pointed(node.parts[0]) else None)


def low_part(node, low):
    """An expression of which only the low byte is read, without what only the rest of it needs"""
    inner = bare(node)
    if inner.kind == "binary" and inner.value == "|":
        left, right = inner.parts
        for one, other in ((left, right), (right, left)):
            shift = bare(one)
            if high_half(one) is not None or shift.kind == "binary" and shift.value == "<<" \
                    and (number_of(shift.parts[1]) or 0) >= 8:
                return low_part(other, low)
    if inner.kind == "binary" and inner.value == "&" and number_of(inner.parts[1]) == 0xFF:
        return low_part(inner.parts[0], low)
    kept = cast_of(inner, BYTE)
    if kept is not None and name_in(kept) in low:
        return bare(kept)
    return inner


def low_bytes(units, named):
    """'named' {function: the pointer it hands the word back through}"""
    places = {}
    for function, pointer in named.items():
        if function not in units:
            raise LeftoverError(f"no function named {function}")
        names = [name for _, _, name, _, _ in units[function].function.params]
        if pointer not in names:
            raise LeftoverError(f"{function} has no {pointer}")
        places[function] = names.index(pointer)
    for unit in units.values():          # every caller reads the byte alone
        if not any(function in unit.words for function in places):
            continue
        look = unit.look()
        for atom in look.way.atoms:
            for place, event in enumerate(atom.events):
                if event[0] != "both" or len(event) < 5 or places.get(said(event[3].parts[0])) != event[4]:
                    continue
                spot = look.reached.number[atom.index, place]
                for use, at in look.reached.uses.get(spot, ()):
                    read = use.events[at]
                    if read[0] == "use" and reads_low(read[2], unit, ()) \
                            or read[0] == "both" and len(read) == 5 and (
                                places.get(said(read[3].parts[0])) == read[4] or read[1].startswith("ignored")):
                        continue
                    raise LeftoverError(f"{unit.name}: reads more than the low byte of what "
                                        f"{said(event[3].parts[0])} hands back")
        for statement in unit.statements():
            for expression in statement.expressions:
                for node in expression.walk():
                    if node.kind == "call" and said(node.parts[0]) in places:
                        given = bare(node.parts[1 + places[said(node.parts[0])]])
                        if given.kind == "name" and named.get(unit.name) != given.value:
                            raise LeftoverError(f"{unit.name}: hands on what {said(node.parts[0])} hands back")
    for function, pointer in named.items():
        unit = units[function]
        look = unit.look()
        for statement in unit.statements():     # (and what it was handed there is read as a byte too)
            for expression in statement.expressions:
                bytes_read = {id(bare(node.parts[0])) for node in expression.walk()
                              if node.kind == "cast" and node.value == BYTE}
                written = {id(bare(node.parts[0])) for node in expression.walk()
                           if node.kind == "assign" and node.value == "="}
                if any(node.kind == "unary" and pointed(node) == pointer and id(node) not in bytes_read | written
                       for node in expression.walk()):
                    raise LeftoverError(f"{function}: reads more than the low byte of *{pointer}")
        low = {name for name, variable in look.variables.items() if variable.type == WORD and not variable.param}
        low.add(f"*{pointer}")
        plain = [(statement, expression) for statement in unit.statements() for expression in statement.expressions]
        while True:                      # the function's words nothing reads the high byte of
            more = set()
            for statement, node in plain:
                target = target_of(node) if statement.kind == "expression" else None
                if target is None:
                    more |= wide(node, False)
                else:
                    more |= wide(node.parts[1], target in low or target in look.variables
                                 and look.variables[target].type == BYTE and node.value in ("=", "+=", "-=", "|=", "&="))
            if not more & low:
                break
            low -= more
        for name in list(low):           # (one a routine is handed the place of stays the word it is)
            if any(node.kind == "unary" and node.value == "&" and name_in(node.parts[0]) == name
                   for _, expression in plain for node in expression.walk()):
                raise LeftoverError(f"{function}: hands on the place of {name}")
        halves = {target_of(node) for statement, node in plain if statement.kind == "expression"
                  and target_of(node) in low and any(high_half(part) is not None for part in node.parts[1].walk())}
        halves.discard(f"*{pointer}")    # the words the other half was put together in: a byte each now
        for statement, node in plain:
            target = target_of(node) if statement.kind == "expression" else None
            if target is None or target not in low and look.variables.get(target, copies.Variable("", WORD, 0)).type != BYTE:
                continue
            if node.value == "=" and (target in low or cast_of(node.parts[1], BYTE) is not None):
                node.parts[1] = low_part(node.parts[1], halves)
            elif node.value == "&=" and number_of(node.parts[1]) == 0xFF and target in halves:
                node.value, node.parts[1] = "=", copy.deepcopy(node.parts[0])
        low = halves
        gone = [id(statement) for statement in unit.statements() if statement.kind == "expression"
                and statement.expressions[0].kind == "assign" and statement.expressions[0].value == "="
                and said(statement.expressions[0].parts[0]) == said(bare(statement.expressions[0].parts[1]))]
        body = unit.function.body
        moved = []
        for statement in body:
            if statement.kind == "declare" and statement.type == WORD:
                moved += [one for one in statement.names if one[0] in low]
                statement.names = [one for one in statement.names if one[0] not in low]
                statement.expressions = [value for _, _, value in statement.names if value is not None]
        if moved:
            body.insert(0, c_text.parse("void f(void)\n{\n\tuint8_t x = 0;\n}\n")[0].body[0])
            body[0].names = moved
            body[0].expressions = [value for _, _, value in moved if value is not None]
        unit.function.body = [statement for statement in body if statement.kind != "declare" or statement.names]
        unit.tidy(gone)
        try:
            changes = copies.Changes(unit.function)
            changes.run()                # (the copies the other half kept apart)
        except copies.Unreadable:
            pass
    return len(named)


# ---- what a routine hands back ----

def write_back(statement, pointer):
    """What "*pointer = value;" writes, or None"""
    node = statement.expressions[0] if statement.kind == "expression" else None
    if node is not None and node.kind == "assign" and node.value == "=" and pointed(node.parts[0]) == pointer:
        return node.parts[1]
    return None


def kept_of(unit, pointer):
    """The variable that starts as "*pointer", or None"""
    for statement in unit.function.body:
        for name, _, value in statement.names if statement.kind == "declare" else ():
            if value is not None and pointed(cast_of(value, WORD) or cast_of(value, BYTE) or value) == pointer:
                return name
    return None


def unchanged(unit):
    count = 0
    for _, stars, pointer, _, _ in unit.function.params:
        name = kept_of(unit, pointer) if stars else None
        if name is None:
            continue
        written = False
        for statement in unit.statements():
            for expression in statement.expressions if statement.kind != "declare" else ():
                for node in expression.walk():
                    written |= node.kind == "assign" and name_in(node.parts[0]) == name \
                        or node.kind in ("postfix", "unary") and node.value in ("++", "--", "&") \
                        and name_in(node.parts[0]) == name
        backs = {id(statement) for statement in unit.statements()
                 if write_back(statement, pointer) is not None
                 and name_in(write_back(statement, pointer)) == name}
        if written or not backs:
            continue
        look = unit.look()
        pending, seen = [], set()
        for atom in look.way.atoms:      # what can write there
            statement = atom.statement
            if statement is None or statement.kind == "declare" or id(statement) in backs:
                continue
            if any(node.kind == "name" and node.value == pointer for expression in statement.expressions
                   for outer in expression.walk() if outer.kind in ("call", "assign") for node in outer.parts
                   for node in (node.walk() if outer.kind == "assign" else [bare(node)])):
                pending += atom.after
        while pending:
            atom = pending.pop()
            if atom.index not in seen:
                seen.add(atom.index)
                pending += atom.after
        gone = {id(atom.statement) for atom in look.way.atoms if id(atom.statement) in backs} \
            - {id(atom.statement) for atom in look.way.atoms if atom.index in seen}
        if gone:
            unit.tidy(gone)
            count += len(gone)
    return count


class Handed(copies.Program):
    """copies.Program's keeps(), whatever pointers a function has among its variables"""

    def reads_first(self, function, place):
        plain, copies.Changes = copies.Changes, Locals
        try:
            return super().reads_first(function, place)
        finally:
            copies.Changes = plain


def early(statements, pointer, last):
    """(how many results are written back before a return that is not the end, whether each is followed by a return or
    the end), in a list of statements; 'last': whether the function ends after it"""
    count, good = 0, True
    for at, statement in enumerate(statements):
        after = statements[at + 1] if at + 1 < len(statements) else None
        if write_back(statement, pointer) is not None:
            if after is None and last:
                continue
            if after is not None and after.kind == "return" and not after.expressions:
                count += 1
            else:
                good = False
        for part in (statement.body, statement.other):
            some, fine = early(part, pointer, last and after is None and statement.kind in ("if", "block"))
            count, good = count + some, good and fine
    return count, good


def all_written(statements, pointer):
    """True if every way out of the list has just written the result back"""
    if not statements:
        return False
    end = statements[-1]
    if write_back(end, pointer) is not None:
        return True
    if end.kind == "block":
        return all_written(end.body, pointer)
    return end.kind == "if" and all_written(end.body, pointer) and all_written(end.other, pointer)


def returned(units, prototypes):
    """The functions whose result goes back as what they return: (their names, the new prototypes)"""
    chosen = {}
    calls = {}
    for unit in units.values():
        for statement in unit.statements():
            for expression in statement.expressions:
                for node in expression.walk():
                    if node.kind == "call" and node.parts[0].kind == "name":
                        calls.setdefault(node.parts[0].value, []).append((unit, statement, expression, node))
    handed = Handed([unit.text() for unit in units.values()])
    for unit in units.values():
        function = unit.function
        if function.type != "void" or function.stars or "_ORIGINAL(" in unit.head:
            continue
        found = [(at, one) for at, one in enumerate(function.params) if one[1] == 1 and one[0].startswith("uint")]
        found = [(at, one, early(function.body, one[2], True)) for at, one in found]
        found = [(at, one) for at, one, (count, good) in found if count and good]
        if len(found) != 1:
            continue
        at, (kind, _, pointer, _, _) = found[0]
        name = kept_of(unit, pointer)
        uses = [node for statement in unit.statements() if statement.kind != "declare"
                for expression in statement.expressions for node in expression.walk()
                if node.kind == "name" and node.value == pointer]
        backs = [statement for statement in unit.statements() if write_back(statement, pointer) is not None]
        ends = [statement for statement in unit.statements() if statement.kind == "return"]
        sites = calls.get(unit.name, [])
        if len(uses) != len(backs) or not all_written(function.body, pointer) \
                or len(ends) != early(function.body, pointer, True)[0] or not sites:
            continue
        if any(statement.kind != "expression" or expression is not node
               or bare(node.parts[1 + at]).kind != "unary" or bare(node.parts[1 + at]).value != "&"
               or name_in(bare(node.parts[1 + at]).parts[0]) is None for _, statement, expression, node in sites):
            continue
        if handed.keeps(sites[0][3], at):
            continue
        chosen[unit.name] = (unit, at, kind, pointer, name, sites)
    for unit, at, kind, pointer, name, sites in chosen.values():
        def back(statements, last):
            done = []
            for statement in statements:
                statement.body = back(statement.body, False)
                statement.other = back(statement.other, False)
                value = write_back(statement, pointer)
                if value is not None:
                    new = copy.copy(statement)
                    new.kind, new.value, new.expressions = "return", None, [value]
                    done.append(new)
                elif not (statement.kind == "return" and done and done[-1].kind == "return"):
                    done.append(statement)
            return done
        function = unit.function
        for statement in function.body:
            if statement.kind == "declare":
                statement.names = [(one, stars, number(0) if one == name else value)
                                   for one, stars, value in statement.names]
                for entry, (one, _, _) in enumerate(statement.names):
                    if one == name:
                        statement.names[entry][2].value = "0"
                statement.expressions = [value for _, _, value in statement.names if value is not None]
        function.body = back(function.body, True)
        params = re.search(rf"^void {unit.name}\(([^\n()]*)\)\n\Z", unit.head, re.M)
        if params is None:
            raise LeftoverError(f"{unit.name}: its head is not as expected")
        words = params[1].split(", ")
        del words[at]
        line = f"{unit.name}({params[1]})"
        new = f"{unit.name}({', '.join(words) or 'void'})"
        unit.set_head("void " + line, f"{kind} {new}")
        prototypes = [one.replace(f"void {line};", f"{kind} {new};") for one in prototypes]
        if not any(f"{kind} {new};" in one for one in prototypes):
            raise LeftoverError(f"{unit.name}: no prototype")
        function.type = kind
        del function.params[at]
        for caller, statement, _, node in sites:
            variable = bare(node.parts.pop(1 + at)).parts[0]
            statement.expressions = [Expression("assign", "=", [variable, node], 0, 0)]
            caller.changed = True
        unit.changed = True
    for unit, _, _, _, _, _ in chosen.values():
        straight(unit)
        unit.tidy()
    return sorted(chosen), prototypes


def straight(unit):
    """"found = look(object); return found;" is "return look(object);\""""
    def visit(statements):
        done = []
        for statement in statements:
            statement.body, statement.other = visit(statement.body), visit(statement.other)
            before = done[-1].expressions[0] if done and done[-1].kind == "expression" else None
            if statement.kind == "return" and statement.expressions and name_in(statement.expressions[0]) \
                    and before is not None and before.kind == "assign" and before.value == "=" \
                    and name_in(before.parts[0]) == name_in(statement.expressions[0]):
                done.pop()
                statement.expressions = [before.parts[1]]
            done.append(statement)
        return done
    unit.function.body = visit(unit.function.body)


# ---- the program ----

def retyped(unit, types, prototypes):
    """The function with its parameters of the profile's "params" ({name: type}) of that plain type: what the program hands
    on in a register can be taken for another thing than it is. Its rules say how they are used then"""
    old = unit.head.rstrip("\n").rsplit("\n", 1)[-1]
    new = old
    for place, (kind, stars, one, *rest) in enumerate(unit.function.params):
        if one in types:
            new = new.replace(f"{kind} {'*' * stars}{one}", f"{types[one]} {one}")
            unit.function.params[place] = (types[one], 0, one, *rest)
    if new == old or not any(old + ";" in one for one in prototypes):
        raise SystemExit(f"LEFTOVERS: {unit.name}: its parameters are not as the profile says")
    unit.set_head(old + "\n", new + "\n")
    unit.changed = True
    return [one.replace(old + ";", new + ";") for one in prototypes]


def tidy_texts(texts, prototypes, table, report=print):
    """The C of the program ({key: C of a function}, its prototypes) without its leftovers. 'table': the profile's
    LEFTOVERS"""
    words = {key: set(re.findall(r"[A-Za-z_]\w*", text)) for key, text in texts.items()}
    units, keys, count, problems = {}, {}, Counter(), []
    for key, text in texts.items():
        unit = Unit(text)
        unit.words = words[key]
        units[unit.name], keys[unit.name] = unit, key
        if not unit.same and unit.function.body:
            raise SystemExit(f"LEFTOVERS: {unit.name}: not written back as it was")
    for name, types in table.get("params", {}).items():
        if name not in units:
            problems.append(f"no function named {name}")
            continue
        prototypes = retyped(units[name], types, prototypes)
    rules = {name: [Rule(*rule) for rule in some] for name, some in table.get("functions", {}).items()}
    everywhere = [Rule(*rule) for rule in table.get("expressions", ())]
    for name in sorted(set(rules) - set(units)):
        problems.append(f"no function named {name}")
    for name, unit in units.items():
        own = rules.get(name, [])
        shared = [rule for rule in everywhere if rule.names <= unit.words]
        if not own and not shared:
            continue
        before, rewriting = unit.look(), Rewriting(unit.function)
        unset = rewriting.unset(before)
        done = 0
        for rule in own:
            times = rewriting.apply(rule)
            done += times
            if times != (rule.times or 1):
                problems.append(f"{name}: {times} times, not {rule.times or 1}, what its rule says: {rule.old!r}")
        for rule in shared:
            done += rewriting.apply(rule)
        if done:
            try:
                rewriting.check(before, unset)
            except BoardCallError as problem:
                problems.append(str(problem))
            rewriting.tidy()
            unit.changed = True
            count["rules"] += done
    problems += [f"a rule nothing uses: {rule.old!r}" for rule in everywhere if not rule.used]
    left, joined = Counter(), []
    for unit in units.values():
        for step in (whole, stepped, unchanged):
            try:
                done = step(unit)
                count[step.__name__] += done
                if done and step is whole:
                    joined.append(unit)
            except copies.Unreadable as problem:
                left[str(problem)] += 1
                break
    try:
        count["low"] = low_bytes(units, table.get("low bytes", {}))
        names, prototypes = returned(units, prototypes)
    except LeftoverError as problem:
        problems.append(str(problem))
        names = []
    if problems:
        raise SystemExit("LEFTOVERS:\n  " + "\n  ".join(problems))
    whole_texts = [unit.text() for unit in units.values()] if joined else []
    results, program = copies.result_types(whole_texts), copies.Program(whole_texts)
    for unit in joined:                  # ("place = word;" is one more copy of a variable: copies.py's step again)
        kept = copy.deepcopy(unit.function)
        try:
            count["copies"] += sum(copies.Changes(unit.function, results, program).run().values())
        except copies.Unreadable:
            unit.function = kept
            count["copies"] += sum(Copied(unit.function, results, program).run().values())
    report(f"leftovers:  {count['whole']} values whose halves were put together again ({count['copies']} copies with them), {count['stepped']} whose high half steps, {count['low']} words handed back "
           f"for their low byte, {count['unchanged']} results written back as they were, {count['rules']} places by the "
           f"profile's rules; returned now: {', '.join(names) or 'none'}")
    if left:
        report("            as they were: " + ", ".join(f"{number} functions ({why})"
                                                       for why, number in left.most_common()))
    return {key: units[name_of(text)].text() if units[name_of(text)].changed else text
            for key, text in texts.items()}, prototypes
