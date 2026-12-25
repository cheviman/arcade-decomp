"""
Name:        state_owners.py
Description: every place of the work RAM that reaches a structure's pointer from a constant or a table has a member
             of that structure there, or is listed (memory.STATE_ADDRESS_BLOCKS)
Version:     0.1.0
Created:     22-12-2026
Modified:    22-12-2026
Author:      Sebastian Toyos

Under another layout than the board's (memory.STATE_NATURAL_LAYOUT, a big-endian host) a structure's pointer is right
only over a declared structure of its own: elsewhere its names' places are not the bytes'. Looked at: pointer_to() of
a constant or a name_ADDRESS, or of an element of a table, into a struct pointer of a laid structure, and OBJECT(),
PLAYER(), OBJECT_PIECE() of a constant. A block listed with a length is used as the first bytes of the structure and
stays in one piece (checked); with 0 it is an address alone. Not looked at: addresses the C computes.
"""
import re

from . import host_order

GLOBALS = ("current_object", "current_player", "object_cursor")
MACROS = {"OBJECT": "object", "PLAYER": "player", "OBJECT_PIECE": "object_piece"}


def stop(reason):
    raise SystemExit(f"state owners: {reason}")


def owners(header, struct, laid, base=0, found=None):
    """{offset: structure} of the laid structures declared in 'struct'."""
    found = {} if found is None else found
    atoms = []
    header.atoms(*header.bodies[struct], 0, (), atoms)
    for atom in atoms:
        element = atom["type"].split()[-1] if atom["type"] and atom["type"].startswith("struct ") else None
        if element is None or element not in header.bodies:
            continue
        width = header.type_size(f"struct {element}")
        for number in range(atom["size"] // width):
            at = base + atom["at"] + number * width
            if element in laid:
                found[at] = element
            else:
                owners(header, element, laid, at, found)
    return found


def check(texts, ram_text, state, laid, tables, image, work_ram, blocks, layout=None, reports_dir=None):
    """'tables': {name: address} of the program's tables; 'layout': the state's new one (natural_layout.Struct)."""
    declared = owners(host_order.Header(ram_text), state, laid)
    start, size = work_ram
    constants = {name: int(value, 16) for name, value in
                 re.findall(r"^#define (\w+_ADDRESS) (0x[0-9A-Fa-f]+)u?\b", ram_text, re.M)}
    found = {}    # {offset: {where it is reached from}}

    def value(text):
        match = re.fullmatch(r"(0x[0-9A-Fa-f]+)u?|(\w+_ADDRESS)(?: ([-+]) (0x[0-9A-Fa-f]+)u?)?", text)
        if not match:
            return None
        if match[1]:
            return int(match[1], 16)
        if match[2] not in constants:
            return None
        return constants[match[2]] + (int(match[4], 16) * (-1 if match[3] == "-" else 1) if match[3] else 0)

    def reached(address, where):
        if address is not None and start <= address < start + size:
            found.setdefault(address - start, set()).add(where)

    for key, text in texts.items():
        pointers = set(GLOBALS)
        for line in re.findall(r"\bstruct (?:object|player|object_piece) (\*[^;()]*)[;,)]", text):
            pointers.update(re.findall(r"\*(\w+)", line))
        for name, expression in re.findall(r"\b(\w+) = pointer_(?:to|if_any)\(([^();]+)\);", text):
            if name not in pointers:
                continue
            table = re.fullmatch(r"(\w+)\[[^\]]*\]", expression)
            if table and table[1] in tables:
                at, values = tables[table[1]], []
                while start <= int.from_bytes(image[at:at + 4], "little") < start + size:
                    values.append(int.from_bytes(image[at:at + 4], "little"))
                    at += 4
                for address in values:
                    reached(address, table[1])
            else:
                reached(value(expression), expression)
        for macro, expression in re.findall(r"\b(OBJECT|PLAYER|OBJECT_PIECE)\(([^();]+)\)", text):
            reached(value(expression), f"{macro}({expression})")
    report, missing = [], []
    for offset in sorted(found):
        where = ", ".join(sorted(found[offset]))
        if offset in declared:
            owner = f"struct {declared[offset]}"
        elif offset in blocks:
            length, why = blocks[offset]
            owner = f"listed: {why}"
            if layout and length:
                moved = {layout.place(at, 2) - at for at in range(offset, offset + length, 2)}
                if len(moved) != 1:
                    stop(f"{start + offset:06X}: its 0x{length:X} bytes do not stay in one piece")
        else:
            owner = "none"
            missing.append(f"{start + offset:06X} ({where})")
        report.append(f"{start + offset:06X}  {owner}  <- {where}")
    if reports_dir is not None:
        reports_dir.mkdir(parents=True, exist_ok=True)
        (reports_dir / "state_owners.txt").write_text("\n".join(report) + "\n", encoding="ascii")
    print(f"owners:     {len(report)} places of the work RAM behind a structure's pointer, {len(missing)} with none")
    if missing:
        stop("no member of the state holds " + "; ".join(missing))
