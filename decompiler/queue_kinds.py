"""
Name:        queue_kinds.py
Description: the link of a queue's record that leads to a native record of the loader's where the bits beside it say
             so (memory.QUEUE_FLAG_KINDS)
Version:     0.1.0
Created:     17-12-2026
Modified:    17-12-2026
Author:      Sebastian Toyos

A queue's record (memory.ROM_QUEUES) keeps a link to the program's data with bits beside it (memory.ROM_FLAGS), and the
link's structure may lead to several kinds (memory.ROM_ANY: const void * in the C). OutRunners' palette uploads keep a
palette_block (read in place) or, with bit 31, a palette_block_list: where the list is one of the loader's native
records (memory.ROM_LINK_RECORDS), the projection's way back from the record's bytes takes the link with the bits as
the native record at the address (rom_view), not the piece's bytes there; without the bits, the bytes as before.

An entry "STRUCT.MEMBER" (a ROM_FLAGS field): the kind, of ROM_LINK_RECORDS and of ROM_ANY's kinds of the member's
structure, its link leads to where all the field's bits are set. Anything else stops the decompile. The record's link
in the host part is the native record itself (host_set_STRUCT stores the pointer the C has, whose address address_of
gives back: the loader keeps where each native record came from), and the way back (STRUCT_unproject, and host_of's
record made from the bytes past the array's end) is queue_view(kind, address) where the bits are set. queue_view also
takes an address of the state an object keeps such a record for in its host part (memory.HOST_RECORD_LISTS,
host_records.py), through host_records' helper."""
from . import memory, pointers

KINDS = {}    # {(struct, member): kind}: setup's


def stop(reason):
    raise SystemExit(f"QUEUE_FLAG_KINDS: {reason}")


def native(struct_kind, other):
    """True where 'other', one of ROM_ANY's kinds of struct_kind, may be a native record: a queue's flagged link."""
    return other in memory.QUEUE_FLAG_KINDS.values() and other in memory.ROM_LINK_RECORDS \
        and other in memory.ROM_ANY.get(struct_kind, ())


def setup(layouts):
    """Checks the option against ROM_FLAGS, ROM_ANY and ROM_LINK_RECORDS (the field's link's structure from the
    layouts and pointers.TARGETS)."""
    KINDS.clear()
    for entry, kind in sorted(memory.QUEUE_FLAG_KINDS.items()):
        struct, _dot, member = entry.partition(".")
        if entry not in memory.ROM_FLAGS:
            stop(f"{entry} is no field of ROM_FLAGS")
        offset = next((off for off, name in layouts.names.get(struct, {}).items() if name == member), None)
        target = pointers.TARGETS.get((struct, offset))
        linked = pointers.link_kind(target[0])[0] if target is not None else None
        if kind not in memory.ROM_LINK_RECORDS:
            stop(f"{entry}: {kind} is no kind the loader makes native records of")
        if kind not in memory.ROM_ANY.get(linked, ()):
            stop(f"{entry}: {kind} is none of the kinds its link leads to ({linked})")
        KINDS[(struct, member)] = kind

