"""The bits of a local above its low byte that only the projection read (memory.DROPPED_HIGH_BYTES, step 9 p9).

A routine of the original keeps a register's whole word where it means only its low byte: it puts a byte into the
register's low byte and stores the word into the state, where nothing reads the high byte back (turntable_scenery_show:
turntable_draw's return, whose low byte takes the object's flags, into item_places' second halfword, which
only its flags bit 5 is read of). With the projection gone, no comparison with the board reads those bits either:
the local keeps the byte alone. Its partial write of the low byte,

    LOCAL = (TYPE)((LOCAL & ~0xFFu) | BYTE);    ->    LOCAL = BYTE;

and the call that gave it the rest, its only other store, a statement of its own:

    LOCAL = CALL(...);                           ->    CALL(...);

The state's bytes then hold 0 where the original held those bits: the scenarios' references are the C's own.
"""
import re

from . import memory


def stop(text):
    raise SystemExit(f"DROPPED_HIGH_BYTES: {text}")


def rewrite(text, function, local):
    """The function's text with the local's high byte dropped."""
    partial = re.compile(rf"^(\s*){local} = \(uint\d+_t\)\(\({local} & ~0xFFu\) \| (.+)\);$", re.M)
    found = partial.findall(text)
    if len(found) != 1:
        stop(f"{function}: {len(found)} partial writes of {local}'s low byte, not one")
    text = partial.sub(lambda match: f"{match.group(1)}{local} = {match.group(2)};", text)
    stores = re.findall(rf"^\s*{local} = (.+);$", text, re.M)
    calls = [store for store in stores if re.fullmatch(r"\w+\(.*\)", store)]
    if len(calls) != 1 or len(stores) != 2:
        stop(f"{function}: {local} has {len(stores)} stores ({len(calls)} of a call's return), not the call's and "
             "the byte's")
    return re.sub(rf"^(\s*){local} = (\w+\(.*\));$", r"\1\2;", text, flags=re.M)


def rewrite_all(texts, names):
    """Every function of memory.DROPPED_HIGH_BYTES rewritten; one named there that is not decompiled stops."""
    if not memory.DROPPED_HIGH_BYTES:
        return
    by_name = {names.get(entry): entry for entry in texts}
    for function, local in sorted(memory.DROPPED_HIGH_BYTES.items()):
        if function not in by_name:
            stop(f"no function {function}")
        texts[by_name[function]] = rewrite(texts[by_name[function]], function, local)
