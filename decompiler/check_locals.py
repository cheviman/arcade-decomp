"""
Name:        check_locals.py
Description: every local of the written C that a function reads is also written by it: one that is only read holds the
             0 or NULL its declaration gives it, which no C means
Version:     0.1.0
Created:     22-12-2026
Modified:    22-12-2026
Author:      Sebastian Toyos

Usage: py tools/core/decompiler/check_locals.py [DIR] (src/); lists file, function and name, and exits 1 when there is any.
"""
import re
import sys
from pathlib import Path

COMMENT = re.compile(r'/\*.*?\*/|//[^\n]*|"(?:\\.|[^"\\\n])*"', re.S)
BODY = re.compile(r"(?m)^[A-Za-z_][^\n;=]*?\b(\w+)\([^;{]*\)\n\{\n((?:.*\n)*?)^\}")
# (a declaration of scalars or pointers; arrays and structures are filled through their members or their address)
DECLARATION = re.compile(r"(?m)^\t+(?:static |volatile )?(?:const )?(?:u?int(?:8|16|32|64)_t|bool|size_t|uintptr_t|"
                         r"(?:const )?(?:struct|union|enum) \w+(?= \*)|void(?= \*))\s+(\**\w+[^;()]*(?:\([^;]*\))?);\n")


def names_of(declared):
    """The names of a declaration's list that start at 0, NULL or nothing: one set to another value is written."""
    found = []
    for part in declared.split(","):
        match = re.fullmatch(r"\s*\**\s*(?:const )?(\w+)\s*(?:=\s*(0u?|NULL|false)\s*)?", part)
        if match:
            found.append(match[1])
    return found


def unwritten(text):
    """[(function, name)] of the locals read and never written."""
    found = []
    text = COMMENT.sub(" ", text)
    for function, body in BODY.findall(text):
        names = [name for declared in DECLARATION.findall(body) for name in names_of(declared)]
        rest = DECLARATION.sub("", body)
        for name in dict.fromkeys(names):
            use = rf"(?<![\w.])(?<!->){name}\b"
            if not re.search(use, rest):
                continue
            written = (rf"{use}(?:\s*(?:\.|->)\s*\w+|\s*\[[^\]]*\])*\s*(?:(?:[-+*/|&^]|<<|>>)?=(?!=)|\+\+|--)",
                       rf"(?:\+\+|--)\s*{name}\b", rf"(?<![\w\)\]] )(?<![&\w])&\s*\(?{name}\b")
            # (a pointer written through is read, not written)
            written = (rf"(?<![\w.*])(?<!->){name}\s*(?:(?:[-+*/%|&^]|<<|>>)?=(?!=)|\+\+|--)", *written[1:],
                       rf"(?<![\w.])(?<!->){name}(?:\.\w+|\[[^\]]*\])+\s*(?:[-+*/%|&^]|<<|>>)?=(?!=)")
            if not any(re.search(form, rest) for form in written):
                found.append((function, name))
    return found


def check(out_dir):
    """[(file, function, name)] over every .c of the written C."""
    return [(path.relative_to(out_dir).as_posix(), function, name) for path in sorted(Path(out_dir).rglob("*.c"))
            for function, name in unwritten(path.read_text(encoding="ascii"))]


if __name__ == "__main__":
    listed = check(sys.argv[1] if len(sys.argv) > 1 else Path(__file__).resolve().parents[3] / "src")
    for path, function, name in listed:
        print(f"{path}: {function}: {name}")
    print(f"{len(listed)} locals read and never written")
    sys.exit(1 if listed else 0)
