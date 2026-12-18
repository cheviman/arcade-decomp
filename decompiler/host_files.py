"""host.c in two files, both measured (step 9, p9: memory.HOST_FILES).

host.c kept what was left of the projection: the code's addresses, the host parts' accessors and clears, the
loader's links. Sebas decided it is not kept apart from the measures: what the game needs as it runs goes to one
file (the host parts of struct HOST, their accessors and clears, the records' halfwords as the program reads
them), and what only the runtime's bus and asset loader still ask in the board's addresses goes to another, so
that the measures show it where it is until the extractor hands the loader those links resolved.

The split is by the definitions' names: a definition goes to the board's file if its name is one of
BOARD_NAMES (or one of memory.BOARD_AREAS', the layers' areas), and to the game's otherwise. The stop for a
place no host part is for, host_outside, is the runtime's then (it tells the place by the state's structures,
not by a board address), so this drops its definition."""
import re

from decompiler import memory

# what only the runtime's bus and asset loader ask for in the board's addresses
BOARD_NAMES = {
    "game_code", "game_code_count", "function_number",       # the code's V70 addresses, for the loader
    "board_register_addresses", "board_device_windows",       # the bus's places of the registers and devices
    "board_device_windows_count", "game_board_arrays",
    "function_families", "object_family", "object_link_slots", "object_link",    # the loader's links
    "rom_place", "rom_view_link", "ram_link", "rom_exact_link",
}

NAME = re.compile(r"([A-Za-z_]\w*)\s*(?:\(|\[|=|;)")
TYPE = re.compile(r"(?:enum|struct|union) ([A-Za-z_]\w*)$")


def blocks(lines):
    """The top-level definitions of 'lines' in order: (name, lines), each with the comment above it."""
    result, pending, current, in_body, in_comment, blank = [], [], None, False, False, True
    for line in "\n".join(lines).split("\n"):
        if current is not None:
            current[1].append(line)
            if line == "{":
                in_body = True
            elif in_body and line in ("}", "};") or not in_body and line.endswith(";"):
                result.append(current)
                current, in_body = None, False
            continue
        if in_comment or line.startswith("/*"):
            pending.append(line)
            in_comment = "*/" not in line
            continue
        if not line.strip():
            blank = True
            if pending:
                raise SystemExit(f"HOST_FILES: a comment of host.c over nothing: {pending[0]}")
            continue
        if not pending and not blank and line.endswith(";") and result and result[-1][1][-1].endswith(";"):
            result[-1][1].append(line)    # (declarations one under the other, as the areas' are: one block)
            continue
        current, pending, blank = (pending, [line]), [], False
        if line.endswith(";"):
            result.append(current)
            current = None
    if current is not None or pending:
        raise SystemExit("HOST_FILES: host.c ends inside a definition or with a comment of none")
    named = []
    for comment, code in result:
        match = NAME.search(code[0]) or TYPE.match(code[0])    # (a type: enum object_family, the loader's)
        if match is None:
            raise SystemExit(f"HOST_FILES: a definition of host.c without a name: {code[0]}")
        named.append((match.group(1), comment + code))
    return named


def split(header, body):
    """{file: text} of host.c's 'body' lines (after its header and #include) in memory.HOST_FILES' two files:
    'header' makes a file's header from its name and description."""
    game_file, *rest = memory.HOST_FILES
    board_file = rest[0] if rest else None    # (none: nothing of host.c is for the runtime any more, step 9 b9b)
    board_names = BOARD_NAMES | {pointer for pointer, _struct, _storage in memory.BOARD_AREAS.values()}
    parts = {file: [] for file in memory.HOST_FILES}
    for name, block in blocks(body):
        if name == "host_outside":
            continue    # (the runtime's: runtime/src/game.c)
        file = board_file if name in board_names else game_file
        if file is None:
            raise SystemExit(f"HOST_FILES: host.c still has {name}, the board's, and no file for it")
        parts[file].append("\n".join(block))
    for file, found in parts.items():
        if not found:
            raise SystemExit(f"HOST_FILES: nothing of host.c goes to {file}")
    return {file: header(file, text) + '#include "game.h"\n\n' + "\n\n".join(parts[file]) + "\n"
            for file, text in memory.HOST_FILES.items()}
