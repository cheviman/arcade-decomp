"""
Name:        tidy.py
Description: the statements of a small program said once: common ends, tests of a bit, loops that count, results always the same
Version:     0.1.0
Created:     24-12-2026
Modified:    24-12-2026
Author:      Sebastian Toyos
"""
from . import tree, value as v
from .program import change_values, inner_blocks, statements, values

COMPARED = ("eq", "ne")


def bit_tests(program):
    """(x >> 5 & 1) != 0 as (x & 0x20) != 0, and x >> 7 != 0 as (x & 0x80) != 0"""
    def asked(value, mask):
        """What of 'value' can have the bits of 'mask'"""
        if value[0] == "or":
            low, high = asked(value[2], mask), asked(value[3], mask)
            return v.make("or", low, high) if low and high else low or high
        return value if v.bits_set(value) & mask else None

    def one(part):
        if part[0] == "slt" and part[3][0] == "c" and not part[3][2] and part[2][0] == "or":
            top = 1 << part[2][1] - 1
            left = asked(part[2], top)
            if left and left != part[2]:
                return v.replace(v.make("ne", v.make("and", left, v.number(top, left[1])), v.number(0, left[1])), one)
        if part[0] not in COMPARED or part[3][0] != "c" or part[3][2]:
            return None
        inner = part[2]
        halves = inner[2] if inner[0] == "trunc" else inner
        if halves[0] == "or":
            for low, high in ((halves[2], halves[3]), (halves[3], halves[2])):
                while high[0] in ("trunc", "zext"):
                    high = high[2]
                while low[0] in ("trunc", "zext"):
                    low = low[2]
                if high == ("shr", 16, low, 8):
                    return v.make(part[0], v.replace(low, one), v.number(0, 16))
        while inner[0] in ("zext", "trunc") and (inner[0] == "zext" or not v.bits_set(inner[2]) >> inner[1]):
            inner = inner[2]
        mask = v.full(inner[1])
        if inner[0] == "and" and inner[3][0] == "c":
            inner, mask = inner[2], inner[3][2]
            while inner[0] in ("zext", "trunc") and (inner[0] == "zext" or not mask >> inner[1]):
                inner = inner[2]
        if inner[0] != "shr":
            return None
        of, by = inner[2], inner[3]
        whole = mask << by & v.full(of[1])
        while of[0] == "zext" and not whole >> of[2][1]:
            of = of[2]
        if whole == 0x8000 and of[1] == 16:
            below = v.make("slt", v.replace(of, one), v.number(0, 16))
            return below if part[0] == "ne" else v.negated(below)
        made = v.make("and", v.replace(of, one), v.number(whole, of[1]))
        return v.make(part[0], made, v.number(0, made[1]))
    for function in program.functions.values():
        for statement in statements(function.body):
            change_values(statement, lambda value: v.replace(value, one))


def same_ends(program, most=14):
    """if (a) { T; return; } R; T; return; as if (!a) { R } T: what is done at the end either way is said once"""
    count = 0
    loops_come_back(program, True)
    for function in program.functions.values():
        nothing = function.type.name == "void" and not function.type.stars
        if nothing and not (function.body and type(function.body[-1]) in (tree.Return, tree.Forever)):
            function.body.append(tree.Return(None))
        changed = True
        while changed:
            changed = ends_of(function.body, most)
            count += changed
    loops_come_back(program, False)
    return count


def ends_of(body, most):
    count = 0
    for statement in body:
        for block in inner_blocks(statement):
            count += ends_of(block, most)
    index = len(body) - 2
    while index >= 0:
        statement = body[index]
        rest = body[index + 1:]
        if type(statement) is tree.If and not statement.no and statement.yes and type(statement.yes[-1]) in (tree.Return, tree.Continue) \
                and len(statement.yes) > 1:
            same = 0
            while same < min(len(statement.yes), len(rest)) and statement.yes[-1 - same] == rest[-1 - same]:
                same += 1
            left = len(rest) - same
            if same == len(statement.yes) and size(rest[:left]) <= most:
                body[index:] = ([tree.If(v.negated(statement.test), rest[:left], None)] if left else []) + rest[left:]
                count += 1
            elif 1 < same < len(statement.yes) and size(rest[:left]) <= most and left:
                body[index:] = [tree.If(statement.test, statement.yes[:-same], rest[:left])] + rest[left:]
                count += 1
        elif type(statement) is tree.If and statement.no and statement.yes:
            while statement.yes and statement.no and statement.yes[-1] == statement.no[-1]:
                body.insert(index + 1, statement.yes.pop())
                statement.no.pop()
                count += 1
        index -= 1
    for statement in body:
        # (one inside the other with nothing else: one test)
        while type(statement) is tree.If and not statement.no and len(statement.yes) == 1 and type(statement.yes[0]) is tree.If \
                and not statement.yes[0].no:
            statement.test, statement.yes = v.make("land", statement.test, statement.yes[0].test), statement.yes[0].yes
            count += 1
    return count


def leaves(body):
    return any(type(one) in (tree.Return, tree.Break, tree.Continue) for one in statements(body))


def size(body):
    return sum(1 for _ in statements(body))


def results_always(program):
    """What a function always leaves the same number in: said by who calls it, and not handed any more"""
    from .webs import own_names
    count = 0
    for function in list(program.functions.values()):
        for index in range(len(function.params) - 1, -1, -1):
            kind, name = function.params[index]
            if not kind.stars:
                continue
            sets, other = [], False
            for statement in statements(function.body):
                if type(statement) is tree.Set and statement.place[3] == ("deref", name):
                    sets.append(statement)
                for value in values(statement):
                    other |= any(part[0] == "leaf" and part[3] in (("deref", name), ("local", name)) for part in v.walk(value))
            numbers = {statement.value for statement in sets}
            if other or len(numbers) != 1 or next(iter(numbers))[0] != "c" or name in program.keeps(function):
                continue
            number = next(iter(numbers))
            gone = {id(statement) for statement in sets}
            from .webs import sweep
            sweep(function.body, gone)
            del function.params[index]
            function.locals.pop("*" + name, None)
            function.locals.pop(name, None)
            for caller in program.functions.values():
                without(caller, caller.body, function.name, index, number)
            program._reads_first.clear()
            program.sign()
            count += 1
    return count


def without(caller, body, called, index, number):
    """The calls without the argument, and what they left there set after them"""
    at = 0
    while at < len(body):
        statement = body[at]
        for block in inner_blocks(statement):
            without(caller, block, called, index, number)
        found = []

        def change(part):
            if part[0] == "leaf" and part[3] == ("call", called):
                found.append(part[4][index])
                kids = tuple(v.replace(kid, change) for kid in part[4])
                return part[:4] + (kids[:index] + kids[index + 1:],)
            return None
        change_values(statement, lambda value: v.replace(value, change))
        for kid in found:
            name = kid[3][1] if kid[3][0] == "ref" else None
            if name is None:
                place = v.leaf(number[1], False, ("deref", kid[3][1]))
            else:
                place = v.leaf(*caller.locals[name], ("local", name))
            body.insert(at + 1, tree.Set("=", place, number))
        at += 1


def own_index(program):
    """A pointer that a loop moves through a record byte by byte stays at the record, and an index moves"""
    count = 0
    for function in program.functions.values():
        for body in all_blocks(function.body):
            at = 0
            while at < len(body):
                loop = body[at]
                made = index_for(function, body, at) if type(loop) in (tree.DoWhile, tree.For, tree.While) else 0
                count += made
                at += 1 + 2 * made
    return count


def all_blocks(body):
    yield body
    for statement in body:
        for block in inner_blocks(statement):
            yield from all_blocks(block)


def index_for(function, body, at):
    loop = body[at]
    for step in loop.body:
        if type(step) is not tree.Set or step.place[3][0] != "local" or step.place[1] != 32:
            continue
        place = step.place
        if step.value != v.make("add", place, v.number(1, 32)):
            continue
        others = [one for one in statements([loop]) if one is not step and type(one) is tree.Set and one.place == place]
        used = [part for one in statements([loop]) if one is not step for value in values(one) + ([one.place] if type(one) is tree.Set else [])
                for part in v.walk(value) if part[0] == "leaf" and place in v.walk(part) and part != place]
        starts = [one.value for one in statements(function.body) if type(one) is tree.Set and one.place == place]
        if any(part[0] == "leaf" and part[3][0] == "number" for value in starts for part in v.walk(value)):
            continue                            # (a list of the program's own, by its name: cursors.py's)
        if others or not used or any(part[3][:2] != ("element", "SOUND_RAM8") for part in used):
            continue
        number = 1 + sum(name.startswith("byte ") for name in function.locals)
        name = f"byte web {number}"
        function.locals[name] = (32, False)
        index = v.leaf(32, False, ("local", name))
        moved = v.make("add", place, index)
        for one in statements([loop]):
            if one is step:
                continue
            change_values(one, lambda value: v.replace(value, lambda part: moved if part == place else None))
        step.place, step.value = index, v.make("add", index, v.number(1, 32))
        body.insert(at, tree.Set("=", index, v.number(0, 32)))
        body.insert(at + 2, tree.Set("=", place, v.make("add", place, index)))
        return 1
    return 0


def one_count(program):
    """for (n = 0; ...; n++) { ... i++; } with i from 0: one count for both"""
    count = 0
    for function in program.functions.values():
        for body in all_blocks(function.body):
            for at in range(len(body) - 1, 0, -1):
                loop = body[at]
                if type(loop) is not tree.For or loop.start.value != v.number(0, loop.start.place[1]) \
                        or loop.step.value != v.make("add", loop.start.place, v.number(1, loop.start.place[1])):
                    continue
                n = loop.start.place
                for step in list(loop.body):
                    if type(step) is not tree.Set or step.place[3][0] != "local" or step.value != v.make("add", step.place, v.number(1, step.place[1])):
                        continue
                    i = step.place
                    start = next((k for k in range(at - 1, -1, -1) if has(body[k], i)), None)
                    if start is None or type(body[start]) is not tree.Set or body[start].place != i or body[start].value != v.number(0, i[1]):
                        continue
                    where = loop.body.index(step)
                    alone = i[1] >= n[1] and loop.test[0] == "ult" and loop.test[2] == n and not v.contains(loop.test[3], i) \
                        and not any(has(one, n) for one in loop.body) and not any(has(one, i) for one in loop.body[where + 1:]) \
                        and not leaves(loop.body[where + 1:]) and not any(type(one) is tree.Continue for one in statements(loop.body)) \
                        and not any(has(one, i) for one in body[start + 1:at]) \
                        and not any(type(one) is tree.Set and one.place == i for one in statements(loop.body) if one is not step)
                    if alone:
                        zero, limit = v.number(0, i[1]), loop.test[3]
                        # (n is looked at past the loop only where it is given a number again)
                        if not any(has(one, n) for one in elsewhere(function.body, [loop])):
                            loop.start, loop.step = tree.Set("=", i, zero), tree.Set("=", i, v.make("add", i, v.number(1, i[1])))
                            loop.test = v.make("slt" if i[2] and limit[0] == "c" else "ult", i, v.zext(limit, i[1]))
                            del loop.body[where]
                            del body[start]
                            count += 1
                            break
                    if any(has(one, i) for one in loop.body[where + 1:]) or any(has(one, n) for one in loop.body) \
                            or any(has(one, i) for one in elsewhere(function.body, [body[start], loop])):
                        continue
                    if any(type(one) is tree.Continue for one in statements(loop.body)) or loop.test[3][0] == "c" and loop.test[3][2] >> 16:
                        continue
                    del loop.body[where]
                    said = v.fitted(n, i[1])
                    for one in statements(loop.body):
                        change_values(one, lambda value: v.replace(value, lambda part: said if part == i else None))
                    del body[start]
                    count += 1
                    break
    return count


def elsewhere(body, but):
    for statement in body:
        if any(statement is one for one in but):
            continue
        if inner_blocks(statement):
            yield Test(statement)
            for block in inner_blocks(statement):
                yield from elsewhere(block, but)
        else:
            yield statement


class Test:
    """The test alone of a statement that has others in it"""

    def __init__(self, statement):
        self.statement = statement


def has(statement, leaf):
    if type(statement) is Test:
        return any(part == leaf or part[0] == "leaf" and part[3] == ("ref", leaf[3][1]) for value in values(statement.statement) for part in v.walk(value))
    return any(part == leaf or part[0] == "leaf" and part[3] == ("ref", leaf[3][1]) for one in statements([statement])
               for value in values(one) + ([one.place] if type(one) is tree.Set else []) for part in v.walk(value))


def known_counts(program):
    """n = x; do { ...; n--; } while (n != 0), where x is not 0, as for (n = 0; n < x; n++)"""
    count = 0

    def walk(body, true):
        nonlocal count
        for at, loop in enumerate(body):
            if type(loop) is tree.If:
                walk(loop.yes, true + [loop.test])
                walk(loop.no or [], true)
            else:
                for block in inner_blocks(loop):
                    walk(block, [])
        at = 0
        while at < len(body):
            loop = body[at]
            if type(loop) is tree.DoWhile and loop.test[0] == "ne" and loop.test[3][0] == "c" and not loop.test[3][2] and loop.test[2][0] == "leaf" \
                    and loop.test[2][3][0] == "local":
                n = loop.test[2]
                steps = [one for one in loop.body if type(one) is tree.Set and one.place == n]
                start = next((k for k in range(at - 1, -1, -1) if has(body[k], n)), None)
                if len(steps) == 1 and steps[0].value == v.make("add", n, v.number(-1, n[1])) and start is not None \
                        and type(body[start]) is tree.Set and body[start].place == n and sum(has(one, n) for one in loop.body) == 1 \
                        and not any(type(one) is tree.Continue for one in statements(loop.body)):
                    x = body[start].value
                    kept = {part for part in v.walk(x) if part[0] == "leaf"}
                    still = all(part[3][0] == "local" for part in kept) and not any(
                        type(one) is tree.Set and one.place in kept for one in statements(body[start + 1:at] + [loop]))
                    more = v.make("ne", x, v.number(0, x[1])) in true or x[0] == "zext" and one_more(x[2]) or one_more(x)
                    if still and more:
                        inside = [one for one in loop.body if one is not steps[0]]
                        body[at] = tree.For(tree.Set("=", n, v.number(0, n[1])), v.make("ult", n, x),
                                            tree.Set("=", n, v.make("add", n, v.number(1, n[1]))), inside)
                        del body[start]
                        at -= 1
                        count += 1
            at += 1

    def one_more(x):
        return x[0] == "add" and x[3] == ("c", x[1], 1) and x[2][0] == "and" and x[2][3][0] == "c" and x[2][3][2] < v.full(x[1])
    for function in program.functions.values():
        walk(function.body, [])
    return count


def empty_loops(program):
    """do { } while (x) as while (x);"""
    for function in program.functions.values():
        for body in all_blocks(function.body):
            for at, loop in enumerate(body):
                if type(loop) is tree.DoWhile and not loop.body:
                    body[at] = tree.While(loop.test, [])


def searches(program):
    """while (t) { n--; ...; if (n != 0) continue; X; break; } as while (n != 0 && t) { n--; ...; } if (n == 0) { X }"""
    count = 0
    for function in program.functions.values():
        # (the inner ones first: what is done with one goes in the block that has it, which then moves whole)
        for body in list(all_blocks(function.body))[::-1]:
            at = 0
            while at < len(body):
                loop = body[at]
                found = type(loop) is tree.While and missing(loop.body)
                if found:
                    steps, n, rest = found
                    start = next((k for k in range(at - 1, -1, -1) if has(body[k], n)), None)
                    if start is not None and type(body[start]) is tree.Set and body[start].place == n and body[start].value[0] == "c" \
                            and body[start].value[2]:
                        zero = v.number(0, n[1])
                        loop.test, loop.body = v.make("land", v.make("ne", n, zero), loop.test), steps
                        body.insert(at + 1, tree.If(v.make("eq", n, zero), rest, None))
                        count += 1
                at += 1
    return count


def missing(body):
    """(the steps, the count, what is done when there are no more) of a search's body, or None"""
    for index, test in enumerate(body):
        if type(test) is not tree.If or test.no or test.test[0] not in COMPARED or test.test[3][0] != "c" or test.test[3][2]:
            continue
        n = test.test[2]
        steps, rest = body[:index], body[index + 1:]
        if n[0] != "leaf" or n[3][0] != "local" or any(type(one) is not tree.Set for one in steps) \
                or sum(one.place == n and one.value == v.make("add", n, v.number(-1, n[1])) for one in steps) != 1 \
                or sum(one.place == n for one in steps) != 1:
            return None
        if test.test[0] == "eq" and not rest and len(test.yes) == 1 and type(test.yes[0]) is tree.Return:
            return steps, n, test.yes
        if test.test[0] == "ne" and len(test.yes) == 1 and type(test.yes[0]) is tree.Continue and rest and type(rest[-1]) is tree.Break \
                and not own(rest[:-1]):
            return steps, n, rest[:-1]
        return None
    return None


def own(body):
    """Whether a break or a continue of the loop a body is in is there"""
    for statement in body:
        if type(statement) in (tree.Break, tree.Continue):
            return True
        if type(statement) in (tree.While, tree.DoWhile, tree.Forever, tree.For):
            continue
        if any(own(block) for block in inner_blocks(statement)):
            return True
    return False


def loops_come_back(program, end):
    """Each loop's body ends in a 'continue' while its ends are looked at ('end'), and in none after"""
    for function in program.functions.values():
        for body in all_blocks(function.body):
            for loop in body:
                if type(loop) not in (tree.Forever, tree.While, tree.For):
                    continue
                if end and not (loop.body and type(loop.body[-1]) in (tree.Return, tree.Break, tree.Continue)):
                    loop.body.append(tree.Continue())
                while not end and loop.body and type(loop.body[-1]) is tree.Continue:
                    loop.body.pop()


def cleared(program, write, fill):
    """for (n = 0; n < 31; n++) { a byte at p = 0; p++; } as a fill of 31 bytes, and p past them"""
    count = 0
    for function in program.functions.values():
        for body in all_blocks(function.body):
            for at, loop in enumerate(body):
                if type(loop) is not tree.For or len(loop.body) != 2 or loop.start.value != v.number(0, loop.start.place[1]) \
                        or loop.test[0] != "ult" or loop.test[3][0] != "c" or type(loop.body[0]) is not tree.Do:
                    continue
                call, step = loop.body[0].value, loop.body[1]
                if call[0] != "leaf" or call[3] != ("call", write) or type(step) is not tree.Set or step.place[3][0] != "local" \
                        or step.value != v.make("add", step.place, v.number(1, step.place[1])) \
                        or call[4][0] != v.zext(step.place, call[4][0][1]) or call[4][1][0] != "c":
                    continue
                times = loop.test[3][2]
                body[at:at + 1] = [tree.Do(v.leaf(32, False, ("call", fill), v.zext(step.place, 32), call[4][1], v.number(times, 32))),
                                   tree.Set("=", step.place, v.make("add", step.place, v.number(times, step.place[1])))]
                count += 1
    return count


def filled_from(program, fill):
    """The low half of a field, and a fill with 0 from its high one on, as the field and a fill of what is after it"""
    count = 0
    for function in program.functions.values():
        for body in all_blocks(function.body):
            at = 0
            while at < len(body) - 1:
                one, after = body[at], body[at + 1]
                if type(one) is tree.Set and one.place[3][0] == "field" and one.place[1] == 16 and one.value[0] == "or" and one.value[3][0] == "c" \
                        and one.value[2] == v.make("and", one.place, v.number(0xFF00, 16)) and type(after) is tree.Do \
                        and after.value[3] == ("call", fill) and after.value[4][1] == v.number(0, after.value[4][1][1]):
                    to, zero, times = after.value[4]
                    symbols = program.symbols
                    field = symbols.structs[symbols.names[one.place[3][1]].struct].fields[one.place[3][2]]
                    if to == v.make("add", one.place[4][0], v.number(field.offset + 1, 32)):
                        one.value = one.value[3]
                        body[at + 1] = tree.Do(after.value[:4] + ((v.make("add", to, v.number(1, 32)), zero, v.number(times[2] - 1, times[1])),))
                        count += 1
                at += 1
    return count


def products(program):
    """for (n = 0; n < 8; n++) x += y; as x += y * 8, and x + x as x * 2"""
    def one(part):
        if part[0] != "add":
            return None
        terms = sum_of(part)
        kinds = list(dict.fromkeys(terms))
        if len(kinds) == len(terms):
            return None
        made = None
        for term in kinds:
            times = terms.count(term)
            inner = v.replace(term, one)
            inner = v.make("mul", inner, v.number(times, part[1])) if times > 1 and term[0] != "c" else inner
            made = inner if made is None else v.make("add", made, inner)
        return made
    count = 0
    for function in program.functions.values():
        for body in all_blocks(function.body):
            for at, loop in enumerate(body):
                if type(loop) is tree.For and len(loop.body) == 1 and type(loop.body[0]) is tree.Set and loop.test[0] == "ult" \
                        and loop.test[3][0] == "c" and loop.start.value == v.number(0, loop.start.place[1]):
                    step, x = loop.body[0], loop.body[0].place
                    if step.value[0] == "add" and step.value[2] == x and not v.contains(step.value[3], x) and v.pure(step.value[3]) \
                            and not v.contains(step.value[3], loop.start.place):
                        body[at] = tree.Set("=", x, v.make("add", x, v.make("mul", step.value[3], v.number(loop.test[3][2], x[1]))))
                        count += 1
        for statement in statements(function.body):
            change_values(statement, lambda value: v.replace(value, one))
    return count


def sum_of(value):
    return sum_of(value[2]) + sum_of(value[3]) if value[0] == "add" else [value]


def whole_sums(program):
    """A sum of 16 bits that is never past them, in 32"""
    addresses = program.symbols.addresses

    def most(value):
        if value[0] == "add":
            return most(value[2]) + most(value[3])
        if value[0] == "mul" and value[3][0] == "c":
            return most(value[2]) * value[3][2]
        if value[0] in ("trunc", "zext") and value[2][0] == "leaf" and value[2][3][0] == "number":
            return addresses[value[2][3][1]]
        return v.bits_set(value)

    def whole(value):
        if value[0] == "add":
            return v.make("add", whole(value[2]), whole(value[3]))
        if value[0] == "mul" and value[3][0] == "c":
            return v.make("mul", whole(value[2]), v.number(value[3][2], 32))
        if value[0] == "trunc" and value[2][1] == 32 and value[2][0] == "leaf" and value[2][3][0] == "number":
            return value[2]
        return v.zext(value, 32)

    def one(part):
        if part[0] == "zext" and part[1] == 32 and part[2][1] == 16 and part[2][0] in ("add", "mul") and most(part[2]) < 0x10000:
            made = whole(part[2])
            return made if made != part else None
        return None
    for function in program.functions.values():
        for statement in statements(function.body):
            change_values(statement, lambda value: v.replace(value, one))


def gives_back_its_own(program):
    """A function that always gives back what it was given: who calls it has it"""
    count = 0
    for function in list(program.functions.values()):
        returns = [one.value for one in statements(function.body) if type(one) is tree.Return]
        if not returns or None in returns or len(set(returns)) != 1:
            continue
        value = returns[0]
        params = [name for _, name in function.params]
        if value[0] != "leaf" or value[3][0] != "local" or value[3][1] not in params \
                or any(type(one) is tree.Set and one.place == value for one in statements(function.body)):
            continue
        index, uses, calls = params.index(value[3][1]), [], 0
        for caller in program.functions.values():
            for body in all_blocks(caller.body):
                for at, one in enumerate(body):
                    if type(one) in (tree.Set, tree.Do) and one.value[0] == "leaf" and one.value[3] == ("call", function.name):
                        uses.append((body, at))
            for one in statements(caller.body):
                calls += sum(part[0] == "leaf" and part[3] == ("call", function.name) for part in (p for value_ in values(one) for p in v.walk(value_)))
        if calls != len(uses):
            continue
        for body, at in uses:
            one = body[at]
            if type(one) is tree.Set:
                given = one.value[4][index]
                body[at:at + 1] = [tree.Do(one.value)] + ([tree.Set("=", one.place, given)] if given != one.place else [])
        for one in statements(function.body):
            if type(one) is tree.Return:
                one.value = None
        function.type = tree.Type("void", 0)
        count += 1
    program._reads_first.clear()
    program.sign()
    return count


def steps_joined(program):
    """x--; x--; as x -= 2, and x &= ~1; x &= ~2; as x &= ~3"""
    count = 0
    for function in program.functions.values():
        for body in all_blocks(function.body):
            at = 0
            while at < len(body) - 1:
                one, two = body[at], body[at + 1]
                if type(one) is tree.Set and type(two) is tree.Set and one.place == two.place and one.value[0] == two.value[0] \
                        and one.value[0] in ("add", "and", "or") and one.value[2] == one.place == two.value[2] \
                        and one.value[3][0] == two.value[3][0] == "c":
                    two.value = v.make(two.value[0], one.value, two.value[3])
                    del body[at]
                    count += 1
                    continue
                at += 1
    return count


# ======== pieces of one variable ========

def sources(value):
    """Where each bit of a value comes from, the lowest first: 0, 1 or (a leaf, its bit); None when a bit is worked out"""
    kind, bits = value[0], value[1]
    if kind == "c":
        return [value[2] >> at & 1 for at in range(bits)]
    if kind == "leaf":
        return [(value, at) for at in range(bits)] if v.pure(value) else None
    if kind not in ("zext", "trunc", "shl", "shr", "and", "or", "mul"):
        return None
    left = sources(value[2])
    if left is None:
        return None
    if kind == "zext":
        return left + [0] * (bits - len(left))
    if kind == "trunc":
        return left[:bits]
    if kind == "shr":
        return left[value[3]:] + [0] * value[3]
    if kind == "shl" or kind == "mul":
        by = value[3] if kind == "shl" else v.power(value[3])
        return ([0] * by + left)[:bits] if by else None
    right = sources(value[3])
    if right is None:
        return None
    none, every = (0, 1) if kind == "or" else (1, 0)
    out = []
    for a, b in zip(left, right):
        if every in (a, b):
            out.append(every)
        elif none in (a, b) or a == b:
            out.append(b if a == none else a)
        else:
            return None
    return out


def one_piece(found):
    """(the leaf, how much lower its bits are, the mask of the ones there) when all the bits come from one, side by side"""
    kept = [(at, one) for at, one in enumerate(found) if one != 0]
    if not kept or any(one == 1 for _, one in kept):
        return None
    leaf, away = kept[0][1][0], kept[0][1][1] - kept[0][0]
    if any(one[0] != leaf or one[1] - at != away for at, one in kept):
        return None
    return leaf, away, sum(1 << at for at, _ in kept)


def pieces(program):
    """The bits of a variable taken apart and put together again, as what they are of it"""
    count = 0

    def length(value):
        return sum(1 for _ in v.walk(value))

    def one(part):
        nonlocal count
        if part[0] in COMPARED and part[3][0] == "c" and not part[3][2] and part[2][0] in ("shl", "shr", "or", "trunc", "zext"):
            found = sources(part[2])
            piece = found and one_piece(found)
            if piece:
                leaf, away, mask = piece
                mask = mask << away if away >= 0 else mask >> -away
                if mask == 0x8000 and leaf[1] == 16:
                    below = v.make("slt", leaf, part[3] if part[3][1] == 16 else v.number(0, 16))
                    count += 1
                    return below if part[0] == "ne" else v.negated(below)
                made = v.make(part[0], v.make("and", leaf, v.number(mask, leaf[1])) if mask != v.full(leaf[1]) else leaf, v.number(0, leaf[1]))
                if length(made) < length(part):
                    count += 1
                    return made
        if part[0] != "or":
            return None
        found = sources(part)
        piece = found and one_piece(found)
        if not piece:
            return None
        leaf, away, mask = piece
        made = v.shift("shr", leaf, away) if away > 0 else v.shift("shl", v.zext(leaf, max(part[1], leaf[1])), -away) if away else leaf
        made = v.fitted(made, part[1])
        if v.bits_set(made) != mask:
            made = v.make("and", made, v.number(mask, part[1]))
        if length(made) >= length(part):
            return None
        count += 1
        return made
    for function in program.functions.values():
        for statement in statements(function.body):
            change_values(statement, lambda value: v.replace(value, one))
    return count


def halves_joined(program):
    """Two variables of 8 bits that always get the two halves of one value, side by side, as the one of 16 they are"""
    count = 0
    for function in program.functions.values():
        changed = True
        while changed:
            changed = False
            sets, near = {}, {}
            for body in all_blocks(function.body):
                for at, one in enumerate(body):
                    if type(one) is tree.Set and one.place[3][0] == "local" and one.place[1] == 8:
                        sets.setdefault(one.place, []).append(one)
                        if at + 1 < len(body) and type(body[at + 1]) is tree.Set and body[at + 1].place[1] == 8:
                            near.setdefault(one.place, []).append((body, at))
            params = {name for _, name in function.params}
            for place, pairs in near.items():
                others = {body[at + 1].place for body, at in pairs}
                if len(others) != 1 or len(pairs) != len(sets[place]):
                    continue
                other = next(iter(others))
                if other[3][0] != "local" or other == place or len(sets[other]) != len(pairs) or {place[3][1], other[3][1]} & params:
                    continue
                words = [word_of(body[at].value, body[at + 1].value) for body, at in pairs]
                if None in words or any(v.contains(word[0], place) or v.contains(word[0], other) for word in words) and len({word[1] for word in words}) != 1 \
                        or len({word[1] for word in words}) != 1 \
                        or any(part[0] == "leaf" and part[3][0] == "ref" and part[3][1] in (place[3][1], other[3][1])
                               for one in statements(function.body) for value in values(one) for part in v.walk(value)):
                    continue
                first_high = words[0][1]
                high, low = (place, other) if first_high else (other, place)
                name = high[3][1]
                whole = v.leaf(16, False, ("local", name))
                said = {high: v.trunc(v.shift("shr", whole, 8), 8), low: v.trunc(whole, 8)}
                for (body, at), (word, _) in sorted(zip(pairs, words), key=lambda one: -one[0][1]):
                    body[at:at + 2] = [tree.Set("=", whole, word)]
                for one in statements(function.body):
                    change_values(one, lambda value: v.simple(v.replace(value, lambda part: said.get(part))))
                function.locals[name] = (16, False)
                function.locals.pop(low[3][1], None)
                changed = True
                count += 1
                break
    return count


def word_of(first, second):
    """(the value of 16 bits whose halves two are, whether the first is the high one), or None"""
    for high, low, up in ((first, second, True), (second, first, False)):
        whole = high[2] if high[0] == "trunc" else None
        if whole and whole[0] == "shr" and whole[1] == 16 and whole[3] == 8 and low == v.trunc(whole[2], 8):
            return whole[2], up
        if high[0] == low[0] == "c":
            return v.number(high[2] << 8 | low[2], 16), True
    return None


def byte_pairs(program, constant):
    """The variables that have a byte of the data only to put it together with the one beside it: {function: names}"""
    found = {}
    for function in program.functions.values():
        sets, uses, paired = {}, {}, {}
        for one in statements(function.body):
            if type(one) is tree.Set and one.place[3][0] == "local" and one.place[1] == 8:
                sets.setdefault(one.place[3][1], []).append(one.value)
            for value in values(one):
                for part in v.walk(value):
                    if part[0] == "leaf" and part[3][0] == "local" and part[1] == 8:
                        uses[part[3][1]] = uses.get(part[3][1], 0) + 1
                    if part[0] == "or":
                        for low, high in ((part[2], part[3]), (part[3], part[2])):
                            if high[0] == "shl" and high[3] == 8 and high[2][0] == low[0] == "zext":
                                for kid in (low[2], high[2][2]):
                                    if kid[0] == "leaf" and kid[3][0] == "local":
                                        paired[kid[3][1]] = paired.get(kid[3][1], 0) + 1
        found[function.name] = {name for name, mine in sets.items() if len(mine) == 1 and constant(mine[0]) and uses.get(name) == paired.get(name)}
    return found


def is_piece(value):
    """Whether a value is only some bits of a variable"""
    found = sources(value) if value[0] in ("trunc", "shr") else None
    piece = found and one_piece(found)
    return bool(piece) and piece[0][3][0] == "local"


def high_halves(program):
    """A variable of 16 bits that is only asked for its high half is that half"""
    count = 0
    for function in program.functions.values():
        params = {name for _, name in function.params}
        for name in [one for one, (bits, _) in function.locals.items() if bits == 16 and one not in params and not one.startswith("*")]:
            place = v.leaf(16, False, ("local", name))
            high = ("shr", 16, place, 8)
            every = asked = 0
            for one in statements(function.body):
                for value in values(one):
                    for part in v.walk(value):
                        every += part[0] == "leaf" and part[3][0] in ("local", "ref") and part[3][1] == name
                        asked += part == high
            if not asked or every != asked:
                continue
            half = v.leaf(8, False, ("local", name))
            for one in statements(function.body):
                change_values(one, lambda value: v.simple(v.replace(value, lambda part: v.zext(half, 16) if part == high else None)))
                if type(one) is tree.Set and one.place[3] == ("local", name):
                    one.place, one.value = half, v.simple(v.trunc(v.shift("shr", one.value, 8), 8))
            function.locals[name] = (8, False)
            count += 1
    return count
