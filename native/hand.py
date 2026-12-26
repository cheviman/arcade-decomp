"""
Name:        hand.py
Description: the few functions a person wrote, where what the original does is of its memory and not of the game
Version:     0.1.0
Created:     25-12-2026
Modified:    25-12-2026
Author:      Sebastian Toyos

A file of the game's has them (NATIVE_HAND in its profile), in parts that begin with a line of their own:
    @function NAME          the function, whole, from its type to its last brace; its comment is the symbols'
    @before NAME            functions of its own file it needs, which go before it and its comment
    @without NAME...        functions the program does without, as what they do is the runtime's
    @instead NAME           a stretch of a function the tool writes ...
    @by                     ... and what is there in its place
    @local NAME             a variable that stretch needs, as C declares it
The variables that nothing uses any more are left out. A stretch that is not there exactly once is an error, and so is a function nobody calls that is still called.
"""
import re

from . import tree


class Hand:
    def __init__(self, text):
        self.problems = []
        self.whole, self.before, self.without, self.instead, self.locals = {}, {}, set(), {}, {}
        for part in re.split(r"^@", text, flags=re.M)[1:]:
            head, _, body = part.partition("\n")
            what, *names = head.split()
            if what == "function":
                self.whole[names[0]] = body.strip("\n")
            elif what == "before":
                self.before[names[0]] = body.strip("\n")
            elif what == "without":
                self.without.update(names)
            elif what == "instead":
                self.instead.setdefault(names[0], []).append([body.strip("\n"), None])
                last = self.instead[names[0]][-1]
            elif what == "by":
                last[1] = body.strip("\n")
            elif what == "local":
                self.locals.setdefault(names[0], []).append("\t" + body.strip())
            else:
                raise SystemExit(f"the functions by hand: @{what}?")

    def text(self, function, said):
        """A function's text, 'said' as the tool wrote it"""
        name = function.name
        if name in self.whole:
            first = self.before.get(name)
            return (f"{first}\n\n" if first else "") + "\n".join(filter(None, [function.comment, self.whole[name]]))
        for old, new in self.instead.get(name, ()):
            if said.count(old) != 1:
                self.problems.append(f"{name}: what is by hand in it is there {said.count(old)} times:\n{old}")
            said = said.replace(old, new)
        first = self.before.get(name)
        return (f"{first}\n\n" if first else "") + (self.declared(name, said) if name in self.instead else said)

    def declared(self, name, said):
        """Its declarations, those of what it still uses"""
        head, _, body = said.partition("\n{\n")
        first, _, rest = body.partition("\n\n")
        out = []
        for line in first.split("\n"):
            stars = re.match(r"\t((?:const )?(?:struct )?\w+) ([^=]*);$", line)
            if not stars:           # one with its first value
                used = re.search(rf"\b{re.search(r'(\w+)(?:\[.*?\])* =', line)[1]}\b", rest)
                out += [line] if used else []
                continue
            used = [one for one in stars[2].split(", ") if re.search(rf"\b{re.search(r'\w+', one)[0]}\b", rest)]
            if used:
                out.append(f"\t{stars[1]} {', '.join(used)};")
        out += self.locals.get(name, [])
        return head + "\n{\n" + "\n".join(out) + "\n\n" + rest

    def prototype(self, function):
        if function.name in self.whole:
            return self.whole[function.name].split("\n{", 1)[0]
        return tree.prototype(function)
