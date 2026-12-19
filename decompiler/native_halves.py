"""
Name:        native_halves.py
Description: a 32-bit read of two 16-bit values of a native record of the loader's at once, as the two members
             (memory.NATIVE_HALF_READS)
Version:     0.1.0
Created:     17-12-2026
Modified:    17-12-2026
Author:      Sebastian Toyos

A native record of the loader's (memory.ROM_LINK_RECORDS) is read member by member, each at its own width: its bytes
are not the chips' any more. OutRunners' lists of colour blocks (struct palette_block_list) start with their length in
bytes as two halfwords, length and length_high (0 in every list of the program's data; a palette fade's own list
writes only the low one), and upload_palette_list reads the two as one 32-bit value ("mov.w [R19+], R9"). The C read
them so while the list was read in place: colour_list->length | ((uint32_t)colour_list->length_high << 16u), each
member by its name (emit's composed_read); a native record has the same two members, so the same C reads it.

An entry "STRUCT.MEMBER": a 16-bit value member of a kind of ROM_LINK_RECORDS, with another 16-bit value member right
after it. A 32-bit read at the member through a pointer to such a record is taken (emit then writes it as the two
members ORed); any other read of a native record's member at a width that is not its own still stops the decompile.
An entry no read takes stops the decompile too."""
from . import memory, pointers

TAKEN = set()    # (the entries a read took)


def stop(reason):
    raise SystemExit(f"NATIVE_HALF_READS: {reason}")


def check(layouts):
    """Each entry is a 16-bit value member of a native record with another right after it."""
    for entry in sorted(memory.NATIVE_HALF_READS):
        struct, _dot, member = entry.partition(".")
        if struct not in memory.ROM_LINK_RECORDS:
            stop(f"{entry}: {struct} is no kind the loader makes native records of")
        members = {name: (offset, what, detail, count) for name, offset, what, detail, count
                   in pointers.LINK_RECORDS.get(struct, ())}
        found = members.get(member)
        if found is None or found[1] != "value" or found[3] is not None or layouts.fields[struct].get(found[0]) != 16:
            stop(f"{entry} is no 16-bit value of struct {struct}")
        after = next((m for m in members.values() if m[0] == found[0] + 2), None)
        if after is None or after[1] != "value" or after[3] is not None or layouts.fields[struct].get(after[0]) != 16:
            stop(f"{entry}: no 16-bit value of struct {struct} right after it")


def takes(struct, offset, bits, names):
    """True for a 32-bit read at an entry's member (names: the struct's {offset: member})."""
    entry = f"{struct}.{names.get(offset)}"
    if bits != 32 or entry not in memory.NATIVE_HALF_READS:
        return False
    TAKEN.add(entry)
    return True


def check_used():
    """Every entry took a read."""
    left = sorted(set(memory.NATIVE_HALF_READS) - TAKEN)
    if left:
        stop(f"no 32-bit read of {', '.join(left)}")
