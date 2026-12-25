"""
Name:        demand.py
Description: which bits of each value of a program are read afterwards, across its functions; what nothing reads goes away:
             what sets it, the parameters and the results that only carried what a register had
Version:     0.1.0
Created:     24-12-2026
Modified:    24-12-2026
Author:      Sebastian Toyos
"""
from . import tree, value as v
from .facts import facts
from .flow import Flow
from .kept import Kept
from .program import change_values, inner_blocks, statements, values
from .webs import sweep

THROUGH = " through"     # "*p through": what the callers read of a result where nothing writes it on the way to the end


def asked_of(live, key):
    """The bits of a variable that are read after a point, by the function or by who called it"""
    return live.get(key, 0) | live.get(key + THROUGH, 0)


class Demand:
    def __init__(self, program):
        self.program = program
        self.known, groups = facts(program)
        self.sure = groups.sure
        self.into, self.out, self.returned = {}, {}, {}      # (function, param), the same, function -> bits
        self.flows, self.live = {}, {}
        self.callers = {name: set() for name in program.functions}
        for name, function in program.functions.items():
            for part in self.calls_in(function):
                self.callers[part[3][1]].add(name)
        for name, function in program.functions.items():
            if name in program.entries or not self.callers[name]:
                for kind, param in function.params:
                    if kind.stars:
                        self.out[name, param] = v.full(function.locals["*" + param][0])
                if function.type.name != "void":
                    self.returned[name] = v.full(v.WIDTHS[function.type.name][0])
        self.work, self.queued = [], set()
        for name in program.functions:
            self.queue(name)
        while self.work:
            name = self.work.pop()
            self.queued.discard(name)
            v.FACTS = self.known[name]
            self.function(name)
        v.FACTS = {}

    def calls_in(self, function):
        for statement in statements(function.body):
            for value in values(statement):
                for part in v.walk(value):
                    if part[0] == "leaf" and part[3][0] == "call" and part[3][1] in self.program.functions:
                        yield part

    def queue(self, name):
        if name not in self.queued:
            self.queued.add(name)
            self.work.append(name)

    def function(self, name):
        function = self.program.functions[name]
        if name not in self.flows:
            self.flows[name] = Flow(function)
            self.live[name] = [{} for _ in self.flows[name].points]
        flow, live = self.flows[name], self.live[name]
        self.name = name
        ends = self.ends(function)
        work, queued = list(flow.points), set(range(len(flow.points)))
        while work:
            point = work.pop()
            queued.discard(point.index)
            after = self.after(name, point, ends)
            new = self.before(function, point, after)
            if new != live[point.index]:
                live[point.index] = new
                for one in point.before:
                    if one.index not in queued:
                        queued.add(one.index)
                        work.append(one)
        start = live[flow.start.index]
        for kind, param in function.params:
            mask = start.get(("*" if kind.stars else "") + param, 0)
            if mask & ~self.into.get((name, param), 0):
                self.into[name, param] = self.into.get((name, param), 0) | mask
                for caller in self.callers[name]:
                    self.queue(caller)

    def ends(self, function):
        return {"*" + param + THROUGH: self.out.get((function.name, param), 0) for kind, param in function.params if kind.stars}

    def after(self, name, point, ends):
        flow, live = self.flows[name], self.live[name]
        if point is flow.end:
            return ends
        if len(point.next) == 1:
            return live[point.next[0].index]
        out = {}
        for one in point.next:
            for key, mask in live[one.index].items():
                out[key] = out.get(key, 0) | mask
        return out

    def before(self, function, point, after):
        statement = point.statement
        if statement is None:
            return {key: mask for key, mask in after.items() if mask}
        into = {key: mask for key, mask in after.items() if mask}
        calls = list(self.flows[function.name].calls(point))
        named = [part for part in calls if part[3][1] in self.program.functions]
        # what the calls set by its place
        asked = {}
        for part in named:
            called = self.program.functions[part[3][1]]
            for (kind, param), kid in zip(called.params, part[4]):
                if not kind.stars:
                    continue
                key = kid[3][1] if kid[3][0] == "ref" else "*" + kid[3][1]
                mask = asked_of(after, key)
                if len(named) > 1:
                    mask = v.full(function.locals[key][0])
                if mask & ~self.out.get((called.name, param), 0):
                    self.out[called.name, param] = self.out.get((called.name, param), 0) | mask
                    self.queue(called.name)
                if len(named) == 1 and param not in self.program.keeps(called):
                    into.pop(key, None)
                    into.pop(key + THROUGH, None)
                asked[key] = asked.get(key, 0) | self.into.get((called.name, param), 0)
        if point.kind == "test":
            value = statement.value if type(statement) is tree.Switch else statement.test
            self.read(value, v.full(value[1]), into)
        elif type(statement) is tree.Set:
            place = statement.place
            if place[3][0] in ("local", "deref"):
                key = "*" * (place[3][0] == "deref") + place[3][1]
                mask = asked_of(into, key)
                into.pop(key, None)
                into.pop(key + THROUGH, None)
                self.read(statement.value, mask, into, whole=True)
            else:
                self.read(statement.value, v.full(place[1]), into)
                for kid in place[4]:
                    self.read(kid, v.full(kid[1]), into)
        elif type(statement) is tree.Return:
            if statement.value is not None:
                self.read(statement.value, self.returned.get(function.name, 0), into, whole=True)
        elif getattr(statement, "value", None) is not None:
            self.read(statement.value, 0, into)
        for key, mask in asked.items():
            if mask:
                into[key] = into.get(key, 0) | mask
        return into

    def read(self, value, mask, into, whole=False):
        """Notes the bits of each variable that are needed for the bits 'mask' of 'value'"""
        kind, bits = value[0], value[1]
        if (whole or not (kind == "leaf" and value[3][0] == "call")) and not mask & v.bits_set(value):
            # (always 0: only() says it so, with nothing read. Never for some of its bits: what sets it is said with the
            # bits that are asked for, and could have the others)
            mask = 0
        if kind == "c":
            return
        if kind == "leaf":
            key = value[3]
            if key[0] in ("local", "deref"):
                if mask:
                    name = "*" * (key[0] == "deref") + key[1]
                    into[name] = into.get(name, 0) | mask
                return
            if key[0] == "call" and key[1] in self.program.functions:
                called = self.program.functions[key[1]]
                if called.type.name != "void" and mask & ~self.returned.get(called.name, 0):
                    self.returned[called.name] = self.returned.get(called.name, 0) | mask
                    self.queue(called.name)
                for (kind_, param), kid in zip(called.params, value[4]):
                    if not kind_.stars:
                        self.read(kid, self.into.get((called.name, param), 0), into)
                return
            if mask or key[0] in ("call", "read"):
                wanted = self.program.argument_bits.get(key[1]) if key[0] == "call" else None
                for kid in value[4]:
                    self.read(kid, v.full(kid[1]) if wanted is None else wanted & v.full(kid[1]), into)
            return
        if not mask and v.pure(value):
            return
        for kid, wanted in zip(v.kids_of(value), needs(value, mask)):
            self.read(kid, wanted, into)


def needs(value, mask):
    """The bits of each part of a value that its bits 'mask' come from"""
    kind, bits = value[0], value[1]
    whole = [v.full(kid[1]) if mask else 0 for kid in v.kids_of(value)]
    if kind == "mul" and v.power(value[3]):
        return [mask >> v.power(value[3]), 0]
    if kind in ("add", "sub", "mul", "neg"):
        return [v.full(mask.bit_length())] * len(whole)
    if kind == "and":
        if value[3][0] == "c":
            return [mask & value[3][2], 0]
        # (what the other never has set is not needed; that it never has it, is)
        a, b = v.bits_set(value[2]), v.bits_set(value[3])
        return [mask & b, mask & (a | ~b)]
    if kind == "or":
        return [mask & ~value[3][2], 0] if value[3][0] == "c" else [mask, mask]
    if kind in ("xor", "not"):
        return [mask] * len(whole)
    if kind == "shl":
        return [mask >> value[3]]
    if kind == "shr":
        return [mask << value[3] & v.full(bits)]
    if kind == "sar":
        wanted = mask << value[3]
        return [wanted & v.full(bits) | (1 << (bits - 1) if wanted >> bits else 0)]
    if kind == "trunc":
        return [mask]
    if kind == "zext":
        return [mask & v.full(value[2][1])]
    if kind == "sext":
        inner = value[2][1]
        return [mask & v.full(inner) | (1 << (inner - 1) if mask >> inner else 0)]
    if kind == "vshl":
        return [v.full(mask.bit_length()), whole[1]]
    if kind == "select":
        return [whole[0], mask, mask]
    return whole


def only(value, mask, demand=None):
    """'value' with nothing in it that its bits 'mask' do not need: what Demand.read found not read is not there"""
    kind, bits = value[0], value[1]
    if not mask & v.bits_set(value) and v.pure(value):
        return v.number(0, bits)
    if kind == "c":
        return value
    if kind == "leaf":
        key = value[3]
        if not value[4]:
            return value
        wanted = [v.full(kid[1]) for kid in value[4]]
        if key[0] == "call" and demand is not None and key[1] in demand.program.functions:
            called = demand.program.functions[key[1]]
            wanted = [None if one.stars else demand.into.get((called.name, param), 0) for one, param in called.params]
        elif key[0] == "call" and demand is not None and key[1] in demand.program.argument_bits:
            wanted = [demand.program.argument_bits[key[1]] & one for one in wanted]
        kids = [kid if one is None else only(kid, one, demand) for kid, one in zip(value[4], wanted)]
        return v.with_kids(value, kids) if any(a is not b for a, b in zip(kids, value[4])) else value
    kids = [only(kid, wanted, demand) if kid[0] != "c" else kid for kid, wanted in zip(v.kids_of(value), needs(value, mask))]
    if kind == "and" and value[3][0] == "c" and not mask & ~value[3][2]:
        return kids[0]
    if kind in ("or", "xor") and value[3][0] == "c" and not mask & value[3][2]:
        return kids[0]
    if kind in ("add", "sub") and value[3][0] == "c" and not v.full(mask.bit_length()) & value[3][2]:
        return kids[0]
    if any(a is not b for a, b in zip(kids, v.kids_of(value))):
        made = v.simple(v.with_kids(value, kids))
        return made if made[1] == bits else value
    return value


def constant_parts(value):
    return v.simple(value) if any(part[0] == "leaf" and part[3] in v.SURE for part in v.walk(value)) else value


def leave_out(program):
    """Takes away what nothing reads; gives how much"""
    demand = Demand(program)
    count = 0
    # in each function: what sets what is not read, and what of a value is not
    for name, function in program.functions.items():
        flow, gone, new = demand.flows[name], set(), {}
        v.FACTS, v.SURE = demand.known[name], demand.sure[name]
        if v.SURE:
            # (a part that is always the same number)
            for statement in statements(function.body):
                change_values(statement, constant_parts)
        ends = demand.ends(function)
        for point in flow.points:
            statement = point.statement
            if statement is not None and not (point.kind == "do" and (type(statement) is tree.Return or
                                              type(statement) is tree.Set and statement.place[3][0] in ("local", "deref"))):
                change_values(statement, lambda value: only(value, v.full(value[1]), demand))
            if point.kind != "do" or type(statement) is not tree.Set or statement.place[3][0] not in ("local", "deref"):
                continue
            key = "*" * (statement.place[3][0] == "deref") + statement.place[3][1]
            mask = asked_of(demand.after(name, point, ends), key)
            if not mask:
                if v.pure(statement.value):
                    gone.add(id(statement))
                    count += 1
                else:
                    calls = [part for part in v.walk(statement.value) if part[0] == "leaf" and part[3][0] in ("call", "read")]
                    if len(calls) == 1:
                        new[id(statement)] = tree.Do(calls[0])
                        count += 1
                continue
            if not mask & v.bits_set(statement.value) and statement.value[0] == "leaf" and not v.pure(statement.value):
                new[id(statement)] = [tree.Do(statement.value), tree.Set("=", statement.place, v.number(0, statement.value[1]))]
                count += 1
                continue
            made = only(statement.value, mask, demand)
            if made != statement.value:
                statement.value = made
                count += 1
        mask = demand.returned.get(name, 0)
        nothing = function.type.name != "void" and not mask
        for statement in statements(function.body):
            if type(statement) is tree.Return and statement.value is not None:
                if nothing and v.pure(statement.value):
                    statement.value = None
                elif nothing:
                    calls = [part for part in v.walk(statement.value) if part[0] == "leaf" and part[3][0] in ("call", "read")]
                    if len(calls) == 1:
                        new[id(statement)] = [tree.Do(calls[0]), tree.Return(None)]
                        statement.value = None
                elif statement.value[0] == "leaf" and not v.pure(statement.value) and not mask & v.bits_set(statement.value):
                    new[id(statement)] = [tree.Do(statement.value), tree.Return(v.number(0, statement.value[1]))]
                    count += 1
                else:
                    statement.value = only(statement.value, mask, demand)
        if nothing and all(statement.value is None for statement in statements(function.body) if type(statement) is tree.Return):
            function.type = tree.Type("void", 0)
            count += 1
        if gone or new:
            sweep(function.body, gone, new)
    v.FACTS, v.SURE = {}, {}
    return count + parameters(program, demand)


def parameters(program, demand):
    """The parameters that nothing reads go; a pointer to what the callers do not read is a value, or a variable of its own"""
    gone, values_, count = set(), set(), 0
    same = Kept(program).same
    for name, function in program.functions.items():
        if name in program.entries:
            continue
        for kind, param in function.params:
            into, out = demand.into.get((name, param), 0), demand.out.get((name, param), 0)
            if kind.stars and not out & ~same[name, param]:         # (nothing reads it, or it comes back as it went)
                (values_ if into else gone).add((name, param))
            elif not kind.stars and not into:
                gone.add((name, param))
    if not gone and not values_:
        return 0
    old = {name: list(function.params) for name, function in program.functions.items()}
    for name, function in program.functions.items():
        mine = {param for one, param in gone | values_ if one == name}
        turned = {}
        for kind, param in function.params:
            if param in mine and kind.stars:
                plain = param.removeprefix("p_")
                new, number_ = plain, 2
                while new in function.locals:
                    new, number_ = f"{plain}_{number_}", number_ + 1
                turned[param] = new
                function.locals[new] = function.locals.pop("*" + param)
                function.locals.pop(param)

        def change(part):
            if part[0] != "leaf":
                return None
            key = part[3]
            if key[0] == "deref" and key[1] in turned:
                return v.leaf(part[1], part[2], ("local", turned[key[1]]))
            if key[0] == "local" and key[1] in turned:           # (the pointer, handed on)
                return v.leaf(32, False, ("ref", turned[key[1]]))
            if key[0] == "call" and key[1] in old:
                kids = []
                for (kind, param), kid in zip(old[key[1]], part[4]):
                    one = key[1], param
                    if one in gone:
                        continue
                    kid = v.replace(kid, change)
                    if one in values_:
                        bits, signed = program.widths[key[1], param]
                        kid = v.leaf(bits, signed, ("local" if kid[3][0] == "ref" else "deref", kid[3][1]))
                    kids.append(kid)
                return part[:4] + (tuple(kids),)
            return None
        if not hasattr(program, "widths") or program.widths_of is not old:
            program.widths = {(one, param): v.WIDTHS[kind.name] for one, params in old.items() for kind, param in params}
            program.widths_of = old
        for statement in statements(function.body):
            change_values(statement, lambda value: v.replace(value, change))
            if type(statement) is tree.Set and statement.place[3][0] == "deref" and statement.place[3][1] in turned:
                place = statement.place
                statement.place = v.leaf(place[1], place[2], ("local", turned[place[3][1]]))
        params = []
        for kind, param in function.params:
            if (name, param) in gone:
                if not kind.stars and not used(function, param):
                    function.locals.pop(param, None)
                count += 1
            elif (name, param) in values_:
                params.append((tree.Type(kind.name, 0), turned[param]))
                count += 1
            else:
                params.append((kind, param))
        function.params = params
    program.widths = program.widths_of = None
    del program.widths, program.widths_of
    program._reads_first.clear()
    program.sign()
    return count


def used(function, name):
    return any(part[0] == "leaf" and part[3][0] in ("local", "ref") and part[3][1] == name
               for statement in statements(function.body)
               for value in values(statement) + ([statement.place] if type(statement) is tree.Set else []) for part in v.walk(value))
