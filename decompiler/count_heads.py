"""A walk of a record's values that starts at a count and goes on into the array right after it.

memory.STATE_COUNT_HEADS (function names): in each function, the three lines

	race = pointer_to(address_of(&RECORD.COUNT));
	racers_left = race[0];
	race++;

(a pointer made from the count's address, the count read through it, the pointer stepped once) are the count read by
its name and the walk started at the array the structure puts right after it, of the count's own type:

	racers_left = RECORD.COUNT;
	race = RECORD.ARRAY;

(OutRunners' game_mode_play: a race record's racer_count, then its race_order). A function with no such three lines one after
the other, a member right after the count that is no array of its type, or a function the program does not have
stops the decompile."""
import re

from . import memory

LINES = re.compile(r"^(\s*)(\w+) = pointer_to\(address_of\(&(.+?)(->|\.)(\w+)\)\);\n"
                   r"\1(\w+) = \2\[0\];\n"
                   r"\1\2\+\+;$", re.M)


def stop(name, reason):
    raise SystemExit(f"STATE_COUNT_HEADS: {name}: {reason}")


def record_struct(text, ram_h, record):
    """The structure of 'record' (game->race_copies[...], race): the last name's, by the function's declaration of a
    variable or ram.h's of a member, or None."""
    name = re.fullmatch(r"(?:.*(?:->|\.))?(\w+)(?:\[.*\])?", record)
    if name is None:
        return None
    found = re.search(rf"\bstruct (\w+) \*{name.group(1)}\b", text) \
        or re.search(rf"^\s*struct (\w+) {name.group(1)}(?:\[[^\]]+\])?;$", ram_h, re.M)
    return found.group(1) if found else None


def following_array(ram_h, struct, count):
    """The array the structure declares right after the member 'count', of its type, or None."""
    body = re.search(rf"^struct {struct}\n\{{\n(.*?)^\}};$", ram_h, re.M | re.S)
    found = re.search(rf"^(\s*)(\w+) {count};\n\1\2 (\w+)\[[^\]]+\];$", body.group(1), re.M) if body else None
    return found.group(3) if found else None


def rewrite(text, name, ram_h):
    """The function's walk from a count into the array after it, as the count and the array (memory.STATE_COUNT_HEADS)."""
    def replace(found):
        indent, pointer, record, arrow, count, value = found.groups()
        struct = record_struct(text, ram_h, record)
        if struct is None:
            stop(name, f"{record} is a record of no structure ram.h declares")
        array = following_array(ram_h, struct, count)
        if array is None:
            stop(name, f"{struct}'s {count} is followed by no array of its type")
        return f"{indent}{value} = {record}{arrow}{count};\n{indent}{pointer} = {record}{arrow}{array};"

    rewritten, taken = LINES.subn(replace, text)
    if not taken:
        stop(name, "no walk that starts at a count (p = pointer_to(address_of(&...)); n = p[0]; p++;)")
    return rewritten
