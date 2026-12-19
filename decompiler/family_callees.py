"""Functions only one family's objects reach, though the handlers of others call into what picks them (memory.
FAMILY_CALLEES, step 9, v9i).

The projection gives each function of the code table the families whose fields of ROM_FIELDS and RAM_FIELDS its
object holds: the one its name starts with, and those the functions it calls run on, which have to hold the fields
they use at the same offsets. A function picked at run time by a value of the object's own (OutRunners' draw_object
jumps by the object's draw mode) is a callee of every handler that calls the picker, though only the objects that set
that value reach it: draw mode 6's draw_object_command runs on draw_object_command.entry, and only crest_clip sets
mode 6 (scenery.c's crest_clip_start; no record of the ROM holds a draw mode of 6). A function of memory.
FAMILY_CALLEES is, in that walk, a callee only of the handlers of the family the option names; the decompile stops
where the name is no function's, the family holds no field of ROM_FIELDS or RAM_FIELDS, the function calls
another (the other families' walks would miss it), or no handler of that family reaches the function (check_used)."""
from . import memory

reached = set()     # the functions of the option that a handler of their family reached: check_used's guard


def check_options(names, families):
    """Each name is a function's, each family one of the projection's."""
    functions = set(names.values())
    for name, family in memory.FAMILY_CALLEES.items():
        if name not in functions:
            raise SystemExit(f"FAMILY_CALLEES: {name!r} is no function's name")
        if family not in families:
            raise SystemExit(f"FAMILY_CALLEES: {name}: {family!r} is no family of ROM_FIELDS or RAM_FIELDS")


def follows(names, target, own, callees):
    """Whether the walk from a handler whose family is 'own' goes on into the function at 'target'. A function of the
    option calls no other: what it called would be left out of the other families' walks with it."""
    family = memory.FAMILY_CALLEES.get(names.get(target))
    if family is None:
        return True
    called = sorted(names.get(c, hex(c)) for c in callees.get(target, ()))
    if called:
        raise SystemExit(f"FAMILY_CALLEES: {names[target]} calls {', '.join(called)}, which the walks of the "
                         f"families but {family} would miss")
    if family != own:
        return False
    reached.add(names[target])
    return True


def check_used():
    for name, family in memory.FAMILY_CALLEES.items():
        if name not in reached:
            raise SystemExit(f"FAMILY_CALLEES: no handler of {family} reaches {name}")
