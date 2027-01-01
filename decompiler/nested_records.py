"""
Name:        nested_records.py
Description: native records held whole inside native records (memory.NESTED_LINK_RECORDS)
Version:     0.1.0
Created:     14-12-2026
Modified:    14-12-2026
Author:      Sebastian Toyos

license:BSD-3-Clause

A record of the program's that the loader makes native (memory.ROM_LINK_RECORDS) can hold records of another kind
whole, one after another (member OUTER NN NAME KIND[COUNT]: a coin chute's entry, coin_chute, holds its two variants,
coin_chute_variant, 8 bytes on). Without this the outer kind stays in the pieces' bytes, and every link in it is a
32-bit number the C turns into a pointer itself. With the inner kind in memory.NESTED_LINK_RECORDS, and both kinds in
ROM_LINK_RECORDS, the outer's struct holds an array of the inner's native structs (struct coin_chute_variant
variants[0x2]), and the outer's descriptor in table.c holds the inner's members once for each record, at its place in
the V70's record and in the host's struct (offsetof(struct coin_chute, variants[1].credits)): the loader fills them as
it fills any member, and needs nothing new.

The inner kind holds only members that stand on their own place: values, links (to records, into the state, into the
board's arrays), functions, devices. A member read from another place (the records or links after the record, the
record after it in a stream, an object's link, which reads its record's function) is refused, and so are records of
several sizes.
"""
import re

from decompiler import memory
from decompiler import pointers
from decompiler import record_variants

# (what an inner kind's member may be: each stands on its own place)
ON_THEIR_OWN = frozenset(("value", "link", "function", "device", "board", "state_byte", "inside", "word", "top"))
ROW = re.compile(r"^\t\{ 0x([0-9A-F]+)u, offsetof\(struct (\w+), ([^)]+)\)(, .*)$")

TAKEN = set()    # (outer, inner) the decompile made native


def member(layouts, kind, name, start, inner, count):
    """The native record 'kind''s member for the records of 'inner' it holds at 'start' (NAME, count of them):
    (name, start, "records_in", inner, count)."""
    if inner not in memory.ROM_LINK_RECORDS:
        raise SystemExit(f"NESTED_LINK_RECORDS: {inner}, held in {kind}, is no kind of ROM_LINK_RECORDS")
    if kind in record_variants.RECORDS or inner in record_variants.RECORDS:
        raise SystemExit(f"NESTED_LINK_RECORDS: {kind} or {inner} is of records of several sizes: not native yet")
    if not count or layouts.nested.get(inner):
        raise SystemExit(f"NESTED_LINK_RECORDS: {kind}'s {name} is no whole number of records of {inner} that hold "
                         "no other structure")
    TAKEN.add((kind, inner))
    return name, start, "records_in", inner, count


def held_natively(outer, inner):
    """Whether the native record 'outer' holds the records of 'inner' as a member (NESTED_LINK_RECORDS): then 'inner'
    may be held inside another structure."""
    return inner in memory.NESTED_LINK_RECORDS and outer in memory.ROM_LINK_RECORDS


def check_taken(link_records):
    """After the native kinds are made: each kind of NESTED_LINK_RECORDS is held by one of them, and holds only
    members that stand on their own place."""
    for inner in sorted(memory.NESTED_LINK_RECORDS):
        if not any(each == inner for _outer, each in TAKEN):
            raise SystemExit(f"NESTED_LINK_RECORDS: no native record holds {inner} (the option takes nothing)")
        for name, _offset, what, _detail, _count in link_records[inner]:
            if what not in ON_THEIR_OWN:
                raise SystemExit(f"NESTED_LINK_RECORDS: {inner}'s {name} is read from another place than its own "
                                 f"({what}): not native inside another record yet")


def inner_first(item):
    """The order record_kinds() makes the kinds' descriptors in: the inner kinds first, so that an outer one finds
    their rows; by name otherwise."""
    return item[0] not in memory.NESTED_LINK_RECORDS, item[0]


def rows(kind, name, start, inner, count, made):
    """The rows of the descriptor of 'kind' for the 'count' records of 'inner' it holds at 'start': the inner kind's
    rows, 'made' already, once for each record, at its place in the V70's record and in the host's struct."""
    size = pointers.STRUCTS[inner]
    lines = []
    for index in range(count):
        for row in made[inner]:
            found = ROW.match(row)
            if found is None or found[2] != inner:
                raise SystemExit(f"NESTED_LINK_RECORDS: {inner}'s descriptor row is not at a place of its own: {row}")
            at = start + index * size + int(found[1], 16)
            path = f"{name}[{index}].{found[3]}" if count != 1 else f"{name}.{found[3]}"
            lines.append(f"\t{{ 0x{at:02X}u, offsetof(struct {kind}, {path}){found[4]}")
    return lines
