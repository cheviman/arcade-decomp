"""
Name:        read_tables.py
Description: the program's tables no C reads, named but neither declared nor loaded (memory.READ_TABLES_ONLY)
Version:     0.1.0
Created:     13-12-2026
Modified:    13-12-2026
Author:      Sebastian Toyos

license:BSD-3-Clause

symbols.txt names every table of the program, so that no byte of the ROM is left unexplained, and the decompile
declares each one in ram.h and loads it through table.c's registry. Most of them the C never reads: the jump tables a
switch replaces, the tables of code no one runs, the tables the decompile reads itself (a task's first registers), the
chips' sums the runtime's tests do without. With memory.READ_TABLES_ONLY, ram.h declares and table.c loads only the
plain tables some C reads: the decompile's (every function's text, game.h, ram.h's other lines, table.c's code) and the
hand-written C of the folders the option lists (the runtime's, the ports'). The others stay in symbols.txt, the assets
keep their bytes, and nothing reads them by name.
"""
import re

from decompiler import memory
from decompiler import pointers

WORD = re.compile(r"[A-Za-z_]\w*")
NOT_CODE = re.compile(r"/\*.*?\*/|//[^\n]*|\"(?:\\.|[^\"\\\n])*\"", re.S)    # comments and strings: no reads
SOURCES = ("*.c", "*.h", "*.cpp")


def plain(name):
    """Whether the table 'name' is only a pointer the loader sets: no links, native records, devices or board links
    of it (rows of their own in table.c, and records others may link to, which this module leaves as they are), and
    no record of the state's (memory.ROM_STATE_RECORDS: a comment of its own in ram.h)."""
    return (name not in pointers.LINK_TABLES and name not in memory.BOARD_LINK_TABLES
            and name not in memory.DEVICE_FIELDS
            and all(name != record or struct not in pointers.LINK_RECORDS
                    for record, struct in pointers.RECORD_TABLES.values())
            and all(name != record for record, _ in pointers.STATE_RECORDS.values()))


def words_of(text):
    """The words of the C 'text' outside its comments and strings."""
    return WORD.findall(NOT_CODE.sub(" ", text))


def read_words(root, texts):
    """The words the C reads: of the C texts 'texts' (the decompile's own) and of the hand-written C under the
    folders of memory.READ_TABLES_ONLY, relative to 'root'."""
    words = set()
    for text in texts:
        words.update(words_of(text))
    for folder in memory.READ_TABLES_ONLY:
        found = [path for pattern in SOURCES for path in sorted((root / folder).rglob(pattern))]
        if not found:
            raise SystemExit(f"READ_TABLES_ONLY: no C under {folder}")
        for path in found:
            words.update(words_of(path.read_text(encoding="utf-8", errors="replace")))
    return words


def declaration(name):
    """The lines of ram.h that declare the loaded table 'name' (memory.Named.declare, LOADED_TABLES)."""
    return re.compile(rf"^(?:extern const void \*{name}_data;|#define {name} \(.*\b{name}_data\)?\)?)$")


def unread(loaded, ram_h, texts, root):
    """The names of the plain tables of 'loaded' ([(address, name)], what table.c's registry would load) that no C
    reads: not in 'texts' (the C of the decompile beside ram.h) nor in ram.h's lines that are not their own
    declarations, nor in the hand-written C. Raises SystemExit when there is none (the option takes nothing)."""
    names = {name for _, name in loaded if plain(name)}
    own = re.compile(r"^(?:extern const void \*(\w+)_data;|#define (\w+) \(.*\b(\w+)_data\)?\)?)$")
    rest = []
    for line in ram_h.splitlines():
        found = own.match(line)
        if found and (found.group(1) in names or (found.group(2) in names and found.group(2) == found.group(3))):
            continue
        rest.append(line)
    words = read_words(root, [*texts, "\n".join(rest)])
    found = sorted(name for name in names if name not in words and f"{name}_data" not in words)
    if not found:
        raise SystemExit("READ_TABLES_ONLY: every table the game loads is read by some C (the option takes nothing)")
    return found


def header(ram_h, names):
    """ram.h without the declarations of the tables 'names'; each must have both its lines there."""
    lines = ram_h.splitlines(keepends=True)
    kept = []
    for name in names:
        pattern = declaration(name)
        count = sum(1 for line in lines if pattern.match(line.rstrip("\n")))
        if count != 2:
            raise SystemExit(f"READ_TABLES_ONLY: ram.h declares {name} in {count} lines, not its two")
    drop = [declaration(name) for name in names]
    for line in lines:
        if not any(pattern.match(line.rstrip("\n")) for pattern in drop):
            kept.append(line)
    return "".join(kept)


def check_unread(names, texts):
    """Raises SystemExit when a C text written after the decision ('texts': projection.c's) reads one of 'names'."""
    words = set()
    for text in texts:
        words.update(words_of(text))
    read = sorted(name for name in names if name in words or f"{name}_data" in words)
    if read:
        raise SystemExit("READ_TABLES_ONLY: read after ram.h left them out: " + ", ".join(read))
