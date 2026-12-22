"""
Name:        state_split.py
Description: the names of the state read and written by their halves or bytes (memory.STATE_HOST_SPLIT)
Version:     0.1.0
Created:     22-12-2026
Modified:    22-12-2026
Author:      Sebastian Toyos

A wider name over values that other code walks or writes on their own (a list link and the word after it, a long over
a video register's halves) cannot be turned with them on a big-endian host (host_order.py). Its accesses are written
as its parts, the low one first, joined by shifts: game/support.h's program_halves32 and set_halves32, state_bytes16
and set_bytes16, which on a little-endian host are the plain accesses. {structure: {name: bits}}."""
import re

READ = {32: "program_halves32", 16: "state_bytes16"}
WRITE = {32: "set_halves32", 16: "set_bytes16"}


def stop(reason):
    raise SystemExit(f"STATE_HOST_SPLIT: {reason}")


def rewrite(texts, split):
    """texts: {entry: C text}, changed in place."""
    for struct, members in sorted(split.items()):
        for name, bits in sorted(members.items()):
            found = 0
            access = rf"\b((?:\w+(?:\[[^\]\n]*\])?(?:->|\.))+{name})\b(?![\w\[])"
            statement = re.compile(rf"^(\t+){access[2:]} ([-+|&^]?)= (.*);$", re.M)

            def write(match):
                indent, target, operator, value = match.groups()
                if operator:
                    value = f"{READ[bits]}(&{target}) {operator} ({value})"
                return f"{indent}{WRITE[bits]}(&{target}, {value});"

            def read(match):
                before = match.string[max(0, match.start() - 1):match.start()]
                return match[0] if before == "&" else f"{READ[bits]}(&{match[1]})"

            for entry, text in texts.items():
                if not re.search(rf"(->|\.){name}\b", text):
                    continue
                lines = text.split("\n")
                for number, line in enumerate(lines):
                    code = line.split("/*")[0]
                    if code.lstrip().startswith(("*", "//")) or not re.search(rf"(->|\.){name}\b", code):
                        continue
                    if re.search(rf"(\+\+|--){access}|{access}(\+\+|--)", line):
                        stop(f"{struct}.{name}: an increment: {line.strip()}")
                    new, count = statement.subn(write, line)
                    if count:
                        head, _, rest = new.partition(", ")
                        new = head + ", " + re.sub(access, read, rest)
                    else:
                        new = re.sub(access, read, line)
                        if re.search(rf"{access} [-+|&^]?= ", line):
                            stop(f"{struct}.{name}: a store inside a statement: {line.strip()}")
                    found += new != line
                    lines[number] = new
                texts[entry] = "\n".join(lines)
            if not found:
                stop(f"{struct}.{name}: nothing in the C reads or writes it")
