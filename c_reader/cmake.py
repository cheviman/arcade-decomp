"""
Name:        cmake.py
Description: a CMakeLists.txt's targets, as CMake would make them with some answers given: their files, the folders they
             include from, what they link with. It knows the commands the repository's use, and says any other
Version:     0.1.0
Created:     31-12-2026
Modified:    31-12-2026
Author:      Sebastian Toyos
"""
import re
from pathlib import Path

WORDS = re.compile(r'#[^\n]*|"((?:[^"\\]|\\.)*)"|([()])|([^\s()"#]+)|\n', re.S)
PASSED = {"cmake_minimum_required", "project", "add_compile_options", "add_compile_definitions", "add_custom_command",
          "target_link_options", "target_compile_features", "message", "string", "set_target_properties"}


class Target:
    def __init__(self, name, kind, sources):
        self.name, self.kind, self.sources = name, kind, sources
        self.include, self.shown, self.links, self.defines, self.options = [], [], [], [], []


class Return(Exception):
    pass


class Cmake:
    def __init__(self, root, given, moved, say):
        """given: the variables CMake or the user would set; moved: [(a folder, the one to read in its place)]"""
        self.root, self.moved, self.say = root, moved, say
        self.vars = {"CMAKE_SOURCE_DIR": str(root), "CMAKE_BINARY_DIR": str(root / "build" / "cmake"), **given}
        self.targets, self.functions, self.asked = {}, {}, []
        self.run_file(root / "CMakeLists.txt")

    def real(self, path):
        path = Path(path)
        path = path if path.is_absolute() else self.root / path
        for old, new in self.moved:
            if path == old or old in path.parents:
                return new / path.relative_to(old)
        return path

    # ---- its commands ----

    @staticmethod
    def commands(text):
        row, name, deep = [], None, 0
        for found in WORDS.finditer(text):
            quoted, paren, word = found.groups()
            if quoted is None and not paren and not word:
                continue
            if name is None:
                name, deep, row = word, 0, []
            elif paren == "(":
                deep += 1
                if deep > 1:
                    row.append(("(", False))
            elif paren == ")":
                deep -= 1
                if not deep:
                    yield name, row
                    name = None
                else:
                    row.append((")", False))
            else:
                row.append((quoted, True) if quoted is not None else (word, False))

    def filled(self, text):
        while True:
            new = re.sub(r"\$\{([\w.]+)\}", lambda m: self.vars.get(m[1], ""), text)
            if new == text:
                return text
            text = new

    def args(self, row):
        out = []
        for text, quoted in row:
            text = self.filled(text)
            out += [text] if quoted else [w for w in text.split(";") if w]
        return out

    def run_file(self, path):
        kept = self.vars.get("CMAKE_CURRENT_LIST_DIR")
        self.vars["CMAKE_CURRENT_LIST_DIR"] = str(path.parent)
        try:
            self.run(list(self.commands(path.read_text(encoding="utf-8"))))
        except Return:
            pass
        if kept:
            self.vars["CMAKE_CURRENT_LIST_DIR"] = kept

    def block(self, rows, at, start, end):
        """The rows of a block, and where it ends"""
        deep, first = 1, at
        while True:
            name = rows[at][0]
            deep += (name == start) - (name == end)
            if not deep:
                return rows[first:at], at + 1
            at += 1

    def run(self, rows):
        at = 0
        while at < len(rows):
            name, row = rows[at]
            at += 1
            if name == "if":
                inside, at = self.block(rows, at, "if", "endif")
                parts, deep = [[row, []]], 0
                for one in inside:
                    if not deep and one[0] in ("elseif", "else"):
                        parts.append([one[1] if one[0] == "elseif" else None, []])
                    else:
                        deep += (one[0] == "if") - (one[0] == "endif")
                        parts[-1][1].append(one)
                for test, does in parts:
                    if test is None or self.true(test):
                        self.run(does)
                        break
            elif name == "foreach":
                inside, at = self.block(rows, at, "foreach", "endforeach")
                words = self.args(row)
                for value in words[1:]:
                    if value not in ("IN", "ITEMS", "LISTS"):
                        self.vars[words[0]] = value
                        self.run(inside)
            elif name == "function":
                self.functions[row[0][0]], at = self.block(rows, at, "function", "endfunction")
            elif name == "return":
                raise Return
            elif name in self.functions:
                pass                        # (the repository's one is the stack's size)
            elif hasattr(self, "do_" + name):
                getattr(self, "do_" + name)(self.args(row))
            elif name not in PASSED:
                self.say(f"CMake's {name} is not read here")

    def true(self, row):
        words = [(self.filled(t), q) for t, q in row]
        place = [0]

        def value(word, quoted):
            if quoted:
                return word
            return self.vars.get(word, word)

        def yes(word, quoted):
            found = value(word, quoted).upper()
            if not quoted and word not in self.vars and word.upper() not in ("ON", "TRUE", "YES", "1"):
                return False
            return found not in ("", "OFF", "FALSE", "NO", "0", "NOTFOUND") and not found.endswith("-NOTFOUND")

        def one():
            word, quoted = words[place[0]]
            place[0] += 1
            if word == "NOT":
                return not one()
            if word == "(":
                found = either()
                place[0] += 1
                return found
            if word == "TARGET":
                place[0] += 1
                return words[place[0] - 1][0] in self.targets
            if place[0] < len(words) and words[place[0]][0] in ("STREQUAL", "MATCHES"):
                other = words[place[0] + 1]
                place[0] += 2
                return value(word, quoted) == value(*other)
            return yes(word, quoted)

        def both():
            found = one()
            while place[0] < len(words) and words[place[0]][0] == "AND":
                place[0] += 1
                found = one() and found
            return found

        def either():
            found = both()
            while place[0] < len(words) and words[place[0]][0] == "OR":
                place[0] += 1
                found = both() or found
            return found

        return either()

    def do_set(self, args):
        if "CACHE" in args:
            args = args[:args.index("CACHE")]
            if args[0] in self.vars:
                return
        self.vars[args[0]] = ";".join(args[1:])

    def do_option(self, args):
        self.vars.setdefault(args[0], args[2])

    def do_find_package(self, args):
        self.vars.setdefault(args[0] + "_FOUND", "TRUE")

    def do_include(self, args):
        path = Path(args[0])
        self.asked.append(path)
        if path.is_file():
            self.run_file(path)

    def do_file(self, args):
        if args[0] not in ("GLOB", "GLOB_RECURSE"):
            self.say(f"CMake's file({args[0]}) is not read here")
            return
        found = []
        for pattern in args[2:]:
            if pattern == "CONFIGURE_DEPENDS":
                continue
            path = Path(pattern)
            folder = self.real(path.parent)
            if folder.is_dir() and "*" not in str(folder):
                found += sorted(folder.rglob(path.name) if args[0] == "GLOB_RECURSE" else folder.glob(path.name))
        self.vars[args[1]] = ";".join(p.as_posix() for p in found)

    def do_list(self, args):
        held = [w for w in self.vars.get(args[1], "").split(";") if w]
        if args[0] == "APPEND":
            held += args[2:]
        elif args[0] == "FILTER":
            pattern = args[4].replace("\\\\", "\\")
            held = [w for w in held if bool(re.search(pattern, w)) == (args[2] == "INCLUDE")]
        elif args[0] == "GET":
            self.vars[args[3]] = held[int(args[2])]
            return
        else:
            self.say(f"CMake's list({args[0]}) is not read here")
        self.vars[args[1]] = ";".join(held)

    def do_add_library(self, args):
        self.targets[args[0]] = Target(args[0], "library", [
            self.real(a) for a in args[1:] if a not in ("STATIC", "EXCLUDE_FROM_ALL")])

    def do_add_executable(self, args):
        self.targets[args[0]] = Target(args[0], "executable", [
            self.real(a) for a in args[1:] if a not in ("WIN32", "EXCLUDE_FROM_ALL")])

    def shares(self, args):
        how = "PUBLIC"
        for word in args[1:]:
            if word in ("PUBLIC", "PRIVATE", "INTERFACE"):
                how = word
            elif word not in ("SYSTEM", "BEFORE", "AFTER"):
                yield how, word

    def target(self, name):
        if name not in self.targets:
            self.say(f"CMake: no target {name}")
            self.targets[name] = Target(name, "library", [])
        return self.targets[name]

    def do_target_include_directories(self, args):
        target = self.target(args[0])
        for how, word in self.shares(args):
            if how != "INTERFACE":
                target.include.append(self.real(word))
            if how != "PRIVATE":
                target.shown.append(self.real(word))

    def do_target_link_libraries(self, args):
        target = self.target(args[0])
        target.links += [(how, word) for how, word in self.shares(args)]

    def do_target_compile_definitions(self, args):
        self.target(args[0]).defines += [word for _, word in self.shares(args)]

    def do_target_compile_options(self, args):
        self.target(args[0]).options += [word for _, word in self.shares(args)]

    # ---- what comes of them ----

    def folders(self, name):
        """The folders a target's files include from, in order"""
        target, out = self.targets[name], []
        out += target.include
        for _, link in target.links:
            if link in self.targets:
                out += self.passed_on(link, set())
        return list(dict.fromkeys(out))

    def passed_on(self, name, seen):
        if name in seen:
            return []
        seen.add(name)
        target = self.targets[name]
        out = list(target.shown)
        for how, link in target.links:
            if how != "PRIVATE" and link in self.targets:
                out += self.passed_on(link, seen)
        return out

    def linked(self, name):
        """Every target a program is linked with, in the order the linker gets them"""
        out, seen = [], set()

        def go(one):
            for _, link in self.targets[one].links:
                if link in self.targets and link not in seen:
                    seen.add(link)
                    out.append(link)
                    go(link)
        go(name)
        return out
