# license:BSD-3-Clause
# copyright-holders:Sebastian Toyos
"""
Name:        second_names.py
Description: a function that only calls another with its own arguments, as they come, is a second name of it: its callers call
             the other
Version:     0.1.0
Created:     31-12-2026
Modified:    31-12-2026
Author:      Sebastian Toyos

A step of an object that does what another's step does is, in the original, an entry of a table that jumps to it. direct.py
takes out the jumps between banks, by their names; this one what is left of the kind once the C is written, whoever has it:
the body is one call, of the same arguments in the same order, and gives what the other gives. It is found from the C, not
from a list. One that goes to another of them goes to where the last goes. An argument the function would cut (its own type is
narrower than the other's) is not the same for every value: that one stays, and is said.

It can run again after a pass that leaves a body with nothing but its call (by_name takes the board's banks out).

The rules (plain_rules/second_names.py):
  KEPT  {name: why}: one that stays a function
"""
import re
from collections import Counter

from decompiler.direct import FORWARD, Direct, DirectError, Jump, body_of, head_of, prototypes_without, split_arguments, \
    without_comments
from decompiler.leftovers import name_of


class SecondNames(Direct):
    """The second names of a program's C"""

    def __init__(self, texts, rules):
        self.names = {key: name_of(text) for key, text in texts.items()}
        self.texts, self.count, self.instead, self.uncalled = texts, Counter(), {}, {}
        self.heads = {name: head_of(texts[key]) for key, name in self.names.items()}
        self.jumps, self.left, kept = {}, [], dict(rules["KEPT"])
        found = {}
        for key, name in self.names.items():
            body = body_of(texts[key])
            call = FORWARD.fullmatch(body[0]) if len(body) == 1 else None
            if call is None or call.group(2) not in self.heads or call.group(2) == name \
                    or split_arguments(call.group(3)) != [one for _, one in self.heads[name].parameters]:
                continue
            if name in kept:
                self.left.append((name, kept.pop(name)))
                continue
            try:
                found[name] = Jump(texts[key], self.heads)
            except DirectError as why:
                self.left.append((name, str(why)))
        if kept:
            raise DirectError("second_names: KEPT names what is no second name: " + ", ".join(sorted(kept)))
        for name, jump in found.items():
            seen = {name}
            while jump.target in found:                     # (one that goes to another of them)
                if jump.target in seen:
                    raise DirectError(f"second_names: {name} goes round")
                seen.add(jump.target)
                jump.target = found[jump.target].target
            self.jumps[name] = jump
        self.gone = set(self.jumps)


def shown(texts, prototypes, files, targets):
    """The prototypes, with those of the functions of 'targets' that were their file's own and are now called before they are
    written, or from another file; their "static" goes"""
    order = {entry: (at, path) for at, (path, entry) in enumerate((path, entry) for path, _, entries in files for entry in entries)}
    names = {name_of(text): key for key, text in texts.items()}
    prototypes, done = list(prototypes), []
    for name in sorted(targets):
        key = names[name]
        head = next(line for line in without_comments(texts[key]).split("\n") if re.match(r"[A-Za-z_].*\)$", line))
        if not head.startswith("static "):
            continue
        at, path = order[key]
        callers = [order[other] for other, text in texts.items() if other != key and re.search(rf"\b{name}\(", text)]
        if all(place > at and one == path for place, one in callers):
            continue
        beside = [other for other, (_, one) in order.items() if one == path and other in texts]
        place = next((where for where, line in enumerate(prototypes) for other in beside
                      if re.match(rf"[a-z][^;(]*\b{name_of(texts[other])}\(", line)), None)
        if place is None:
            raise DirectError(f"second_names: {name}: no prototype of {path}")
        prototypes.insert(place, head.replace("static ", "", 1) + ";")
        texts[key] = texts[key].replace("static " + head[7:], head[7:], 1)
        done.append(name)
    return prototypes, done


def tidy(texts, prototypes, parts, opened, rules, report=print):
    """The program's C and prototypes ({entry: text}), changed; see plainer.py"""
    second = SecondNames(texts, rules)
    done = second.run()
    before, said = parts.direct                             # (for what is apart: write_program)
    for jump in before.jumps.values():
        jump.target = second.jumps[jump.target].target if jump.target in second.jumps else jump.target
    before.jumps = {**before.jumps, **second.jumps}
    parts.direct = (before, said)
    parts.second_names = sorted({*getattr(parts, "second_names", ()), *second.gone})
    report(f"second_names: {len(second.gone)} functions that only called another gone, and {second.count['calls']} calls go to the "
           f"other; {len(second.left)} stay")
    for name, why in second.left:
        report(f"              {name}: {why}")
    prototypes, named = shown(done, prototypes_without(prototypes, second.gone), parts.files,
                              {jump.target for jump in second.jumps.values()})
    if named:
        report(f"              called before they are written now, and so with a prototype: {', '.join(named)}")
    return done, prototypes
