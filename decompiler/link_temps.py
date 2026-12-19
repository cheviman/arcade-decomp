"""
Name:        link_temps.py
Description: a temporary that holds a native record's link into the state is that pointer (memory.STATE_LINK_TEMPS)
Version:     0.1.0
Created:     14-12-2026
Modified:    14-12-2026
Author:      Sebastian Toyos

license:BSD-3-Clause

The V70 reaches a value through a pointer in memory in one instruction (insert_coin's inc.b [4[R19]]: the coin
meter's pulses owed, through its coin chute's entry), and the decompile reads the pointer into a temporary of its own
first. Where the record is one the loader makes native (memory.ROM_LINK_RECORDS) and the member a link into the state
(pointers.LINK_STATE), the member is a host pointer and holds no number: read whole into the temporary, it would be
"read as a number". With the function and the member in memory.STATE_LINK_TEMPS, the temporary is that pointer, of
the kind the member leads to, as a temporary of memory.ROM_TEMPS is a pointer of the program's data.
"""
from . import memory
from . import pointers

USED = set()    # (function, "kind.member") a temporary took


def kind(writer, value):
    """The kind of the state the link member of a native record 'value' reads whole leads to, when the function and
    the member are in memory.STATE_LINK_TEMPS; else None."""
    found = writer.link_record_member(value) if getattr(value, "bits", None) == pointers.POINTER_BITS else None
    if found is None or (found[0], found[1]) not in pointers.LINK_STATE:
        return None
    entry = (writer.function.name, f"{found[0]}.{found[1]}")
    if entry not in memory.STATE_LINK_TEMPS:
        return None
    USED.add(entry)
    return found[3]


def check_used():
    """Each entry of memory.STATE_LINK_TEMPS was a temporary's: the function reads that member whole into one."""
    for function, member in sorted(set(memory.STATE_LINK_TEMPS) - USED):
        raise SystemExit(f"STATE_LINK_TEMPS: {function} reads no link into the state {member} of a native record into "
                         "a temporary")
