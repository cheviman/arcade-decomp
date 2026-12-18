"""
Name:        links.py
Description: the links of the program's data as the game keeps them: a function, a record of a kind, a value of
             an array, written into the assets instead of an address for the loader to look up
Version:     0.1.0
Created:     18-12-2026
Modified:    18-12-2026
Author:      Sebastian Toyos

The C keeps the number of a function, a pointer to a native record or into an array, never the address the
original holds. Which places of the program's data hold one, and what each address is, is known when the game is
decompiled: tools/decompile.py writes it in asset_links.txt (memory.ASSET_LINKS) and the extractor writes each
link in the typed format as what it is, so that the game's loader takes it as it comes:

    name()              the function, by its number in the game (functions.txt, beside names.txt)
    kind:name+0xNN      the native record of that kind at a place of the program's data, the one an object that
                        runs the record's function starts with; 'data:' for data read in place
    array[0xNN]         the value NN of one of the game's arrays (its text layer's cells, its sprite entries...)

A value that is none of them (0, a list's end, a number where a link may be) stays a number. Without the file
(a game whose loader looks the addresses up) every value reads as before.

asset_links.txt, a line each:
    function NUMBER NAME                          a function the game's state can hold, by its number
    object NAME PLACE KIND                        what an object that runs it keeps at PLACE of struct object (KIND-N: N
                                                  bytes before it, which no record of the data gives)
    array NAME FIRST LAST STEP                    an array: its first and last values' addresses, and their bytes
    member STRUCT OFFSET function                 what a member of a record is: a function,
    member STRUCT OFFSET object HANDLER PLACE     the link an object starts with (its function at HANDLER),
    member STRUCT OFFSET array NAME               a value of an array, by its address (or its low half),
    member STRUCT OFFSET jump NAME                or by a list's jump word (8000 and the value's index)
"""
import re

from . import common

FILE = "asset_links.txt"
DATA = "data"           # the kind of a link to data read in place
NO_LINK_ABOVE = 0xFFFFFF    # no address of the program's data
JUMP = 0x8000

_LINKS = {}

_FUNCTION = re.compile(r"(\w+)\(\)$")
_VALUE = re.compile(r"(\w+)\[(0x[0-9A-F]+)\]$")
_JUMP = re.compile(r"jump:(\w+)\[(0x[0-9A-F]+)\]$")
_RECORD = re.compile(r"(\w+):(\w+(?:\+0x[0-9A-F]+)?)$")


def _load():
    """The file's links: {"functions": {address: name}, "numbers": {name: number}, "objects": {(name, place):
    kind}, "arrays": {name: (first, last, step)}, "members": {(struct, offset): (what, ...)}}."""
    if _LINKS:
        return _LINKS
    _LINKS.update(functions={}, numbers={}, objects={}, arrays={}, members={})
    path = common.ROOT / FILE
    if not path.is_file():
        return _LINKS
    named = common._names()["name"]
    for number, line in enumerate(path.read_text(encoding="ascii").splitlines(), 1):
        words = line.split()
        if not words or words[0].startswith("#"):
            continue
        what, rest = words[0], words[1:]
        if what == "function" and len(rest) == 2:
            if rest[1] not in named:
                raise SystemExit(f"{FILE}:{number}: symbols.txt has no function {rest[1]} (decompile again)")
            _LINKS["functions"][named[rest[1]]] = rest[1]
            _LINKS["numbers"][rest[1]] = int(rest[0])
        elif what == "object" and len(rest) == 3:
            _LINKS["objects"][rest[0], int(rest[1], 16)] = rest[2]
        elif what == "array" and len(rest) == 4:
            _LINKS["arrays"][rest[0]] = tuple(int(value, 16) for value in rest[1:])
        elif what == "member" and len(rest) >= 3 and rest[2] in ("function", "object", "array", "jump"):
            detail = tuple(int(value, 16) for value in rest[3:]) if rest[2] == "object" else tuple(rest[3:])
            _LINKS["members"][rest[0], int(rest[1], 16)] = (rest[2], *detail)
        else:
            raise SystemExit(f"{FILE}:{number}: '{line}' is no line of this file")
    return _LINKS


def numbers():
    """{function's name: its number}, empty for a game without the file."""
    return _load()["numbers"]


# ---- an address as the link it is (None: none, the value as it was) ----

def function_text(address):
    name = _load()["functions"].get(address)
    return None if name is None else f"{name}()"


def object_text(handler, place, address, shown):
    """The link 'address' of an object that runs the function at 'handler', kept at 'place' of struct object;
    'shown', the address as text (a name, or hex)."""
    function = _load()["functions"].get(handler)
    kind = _LINKS["objects"].get((function, place))
    if kind is None or not 0 < address <= NO_LINK_ABOVE:
        return None
    if "-" in kind:
        raise SystemExit(f"{FILE}: {function} keeps {shown} some bytes before its record: no link the assets have")
    return f"{kind}:{shown}"


def array_text(array, value, bits, jump=False):
    """The value of 'array' the 'bits' bits 'value' are the address of (its low half for 16), or a jump to."""
    found = _load()["arrays"].get(array)
    if found is None:
        return None
    first, last, step = found
    if jump:
        index = value & ~JUMP if value & JUMP else -1
        return f"jump:{array}[0x{index:X}]" if 0 <= index <= (last - first) // step else None
    address = value if bits == 32 else first & 0xFFFF0000 | value
    if not first <= address <= last or (address - first) % step:
        return None
    return f"{array}[0x{(address - first) // step:X}]"


def member_text(structure, offset, value, bits, record_u32, shown):
    """The link member 'offset' of a record of 'structure' holds, or None: 'record_u32' reads another 32-bit value
    of the record (the function beside it), 'shown' gives an address as text."""
    found = _load()["members"].get((structure, offset))
    if found is None:
        return None
    what, *detail = found
    if what == "function":
        return function_text(value)
    if what == "object":
        return object_text(record_u32(detail[0]), detail[1], value, shown(value))
    return array_text(detail[0], value, bits, what == "jump")


# ---- and back, for the assets' check against the ROM ----

def value_of(token, bits, resolve):
    """The value the original holds for a link's text, or None when 'token' is no link ('resolve': a name's
    address)."""
    found = _FUNCTION.match(token)
    if found:
        return resolve(found.group(1))
    found = _JUMP.match(token)
    if found and found.group(1) in _load()["arrays"]:
        return JUMP | int(found.group(2), 16)
    found = _VALUE.match(token)
    if found and found.group(1) in _load()["arrays"]:
        first, _last, step = _LINKS["arrays"][found.group(1)]
        return first + int(found.group(2), 16) * step & (1 << bits) - 1
    found = _RECORD.match(token)
    if found:
        return int(found.group(2), 16) if found.group(2).startswith("0x") else resolve(found.group(2))
    return None
