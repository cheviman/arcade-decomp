"""
Name:        handback_returns.py
Description: a function's one result, a handback line's pointer into an array of the board's areas, returned as that
             pointer (memory.HANDBACK_RETURNS)
Version:     0.1.0
Created:     16-12-2026
Modified:    16-12-2026
Author:      Sebastian Toyos

memory.HANDBACK_RETURNS: a function whose one result is the register a handback line types as a pointer into an
array of the board's areas (step 9, t9c). OutRunners' test_mode_draw_minutes_seconds takes the cell it draws at in R11
and hands back the next line's cell there; once its callers read nothing else it leaves (the seconds R0 held), the
handback is its returned value, and the C returns the pointer (uint16_t *), as the parameter it takes and moves, not
the number the original's register holds (which its callers convert back with pointer_to()).

Each stops the decompile: a name of the option that is no function, one that hands back other values too, whose
returned register no handback line types with a kind of array of the board's areas, or that the function does not
take as its parameter; a return of another variable than the parameter's (moved or not); after the C, a function of
the option no result was typed for."""
from . import memory

typed = set()    # entries the rule typed the result of (decompile.py's guard)


def refuse(writer, text):
    raise SystemExit(f"HANDBACK_RETURNS: {writer.emitter.names.get(writer.entry)}: {text}")


def kind(writer, index, name):
    """The kind of array of the board's areas the function returns in register 'index' (C variable 'name' at a
    Return), by its handback line; None for a function the option does not name."""
    function = writer.emitter.names.get(writer.entry)
    if function not in memory.HANDBACK_RETURNS:
        return None
    signature = writer.emitter.signatures[writer.entry]
    if signature.results != {("r", index)}:
        refuse(writer, "hands back more than the one value it returns")
    struct = writer.emitter.handback_struct(writer.entry, index)
    if struct is None or struct not in memory.array_kinds():
        refuse(writer, "no handback line types what it returns as a pointer into an array of the board's areas")
    if ("r", index) not in signature.params:
        refuse(writer, "returns a register it does not take as its parameter")
    if name != writer.emitter.param_name(writer.entry, ("r", index)):
        refuse(writer, f"returns {name}, not its parameter's variable")
    typed.add(writer.entry)
    return struct


def check_used(names):
    """Stops where a function of the option had no result typed (decompile.py, after the C)."""
    entries = {name: entry for entry, name in names.items()}
    for function in sorted(memory.HANDBACK_RETURNS):
        if function not in entries:
            raise SystemExit(f"HANDBACK_RETURNS: {function} is no function")
        if entries[function] not in typed:
            raise SystemExit(f"HANDBACK_RETURNS: {function}: no result the rule typed")


def passed(writer, call, index):
    """The kind kind() gives where the function ends calling another (a TailCall 'call') that leaves register 'index'
    alone: what the function returns is its own variable there; None for a callee that hands the register back."""
    if writer.emitter.names.get(writer.entry) not in memory.HANDBACK_RETURNS or call.target is None:
        return None
    target = writer.emitter.resolve(call.target & 0xFFFFFF, getattr(call, "entry", None))[0]
    if ("r", index) in writer.emitter.signatures[target].results:
        return None
    return kind(writer, index, writer.register_value(index))
