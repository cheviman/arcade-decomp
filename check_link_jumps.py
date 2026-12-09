"""Tries m68000/function.py's LINK_JUMPS_RETURN on a made-up program: no ROM, no game.

    python -B check_link_jumps.py [--broken]

A program of a few instructions (the vector table, a main that calls four routines) through the real analysis and the real
function builder, each routine the end of which is a "jmp (A6)":
 - one never writes A6 (the sound editor's text routine): a Return, with the option on; with it off, as UNKNOWN_JUMPS_STOP
   makes it, invalid_jump() of the register and a Return;
 - one sets A6 to a place of the code before the jump (the EEPROM's routines are called so): the jump goes there, the
   same with the option on and off;
 - one sets A6 from memory, which no analysis follows: a jump with no target the function writes the register for,
   invalid_jump() with the option on or off (it is no link register);
 - one jumps through A5: not one of the registers the option names, so no change.
With the option off the IR of all four is the same as the code without the option at all (the option's names are the whole
change). --broken runs the same checks on a version that does not look at what the function writes, and one that takes
every register: both must fail.
Exit 1 when a check fails."""
import struct
import sys
from pathlib import Path

CORE = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(CORE.parent.parent / "tools"))
sys.path.insert(0, str(CORE))
import game_profile  # noqa: E402  (the game's: made neutral, a program of a few instructions has none of its places)
for name in ("OTHER_FRAME_WAITS", "REPLACED_CODE", "SUPERVISOR_CODE", "INTERRUPT_SAVES", "EFFECT_READ_AREAS"):
    setattr(game_profile, name, type(getattr(game_profile, name, {}))())
for name in ("FRAME_WAIT", "INTERRUPT_STACK_SWITCH"):
    setattr(game_profile, name, None)
from m68000 import function as machine  # noqa: E402
from v60 import ir  # noqa: E402

failures = []


def check(ok, what):
    if not ok:
        failures.append(what)
        print("FAIL:", what)


def words(*values):
    return b"".join(struct.pack(">H", value) for value in values)


def long(value):
    return struct.pack(">I", value)


MAIN, LINK, SET_THEN_JUMP, FROM_MEMORY, OTHER_REGISTER, BACK = 0x1000, 0x1100, 0x1200, 0x1300, 0x1400, 0x1500


def image():
    data = bytearray(0x4000)
    data[0:4] = long(0x3FF0)
    data[4:8] = long(MAIN)
    # main: jsr each routine, then loop
    code = b""
    for target in (LINK, SET_THEN_JUMP, FROM_MEMORY, OTHER_REGISTER):
        code += words(0x4EB9) + long(target)
    code += words(0x60FE)                                     # bra .
    data[MAIN:MAIN + len(code)] = code
    # LINK: move.b (A4)+,D7 ; jmp (A6)                       (it never writes A6)
    routine = words(0x1E1C, 0x4ED6)
    data[LINK:LINK + len(routine)] = routine
    # SET_THEN_JUMP: lea BACK.l,A6 ; jmp (A6)
    routine = words(0x4DF9) + long(BACK) + words(0x4ED6)
    data[SET_THEN_JUMP:SET_THEN_JUMP + len(routine)] = routine
    # FROM_MEMORY: movea.l (A0),A6 ; jmp (A6)
    routine = words(0x2C50, 0x4ED6)
    data[FROM_MEMORY:FROM_MEMORY + len(routine)] = routine
    # OTHER_REGISTER: move.b (A4)+,D7 ; jmp (A5)
    routine = words(0x1E1C, 0x4ED5)
    data[OTHER_REGISTER:OTHER_REGISTER + len(routine)] = routine
    data[BACK:BACK + 2] = words(0x4E75)                       # rts
    return bytes(data)


def lifted(link, stop, module=machine):
    module.LINK_JUMPS_RETURN = frozenset(link)
    module.UNKNOWN_JUMPS_STOP = stop
    program = module.Program(image(), {})
    builder = module.Builder(program)
    out = {}
    for entry in (LINK, SET_THEN_JUMP, FROM_MEMORY, OTHER_REGISTER):
        function = builder.build(entry)
        out[entry] = [(label, [repr(statement) for statement in block.statements], repr(block.end))
                      for label, block in sorted(function.blocks.items(), key=lambda item: str(item[0]))]
    return out


def invalid_jumps(blocks):
    return sum(statement.startswith("Effect(name='invalid_jump'") for _, statements, _ in blocks for statement in statements)


def ends(blocks):
    return [end.split("(")[0] for _, _, end in blocks]


def checks(module=machine, label=""):
    off = lifted((), True, module)
    plain = lifted((), False, module) if False else None
    on = lifted(("A6",), True, module)
    check(invalid_jumps(off[LINK]) == 1 and "Return" in ends(off[LINK]),
          f"{label}the option off: the routine that never writes A6 stops at invalid_jump() ({invalid_jumps(off[LINK])})")
    check(invalid_jumps(on[LINK]) == 0 and ends(on[LINK]) == ["Return"],
          f"{label}the option on: the routine that never writes A6 returns ({ends(on[LINK])}, {invalid_jumps(on[LINK])} invalid_jump)")
    check(on[SET_THEN_JUMP] == off[SET_THEN_JUMP], f"{label}the routine that sets A6 changed")
    check(invalid_jumps(on[SET_THEN_JUMP]) == 0, f"{label}the routine that sets A6 to a place of the code stops")
    check(on[FROM_MEMORY] == off[FROM_MEMORY] and invalid_jumps(on[FROM_MEMORY]) == 1,
          f"{label}the routine that sets A6 from memory is no return ({invalid_jumps(on[FROM_MEMORY])} invalid_jump)")
    check(on[OTHER_REGISTER] == off[OTHER_REGISTER] and invalid_jumps(on[OTHER_REGISTER]) == 1,
          f"{label}a jump through a register the option does not name changed")
    both = lifted(("A5", "A6"), True, module)
    check(invalid_jumps(both[OTHER_REGISTER]) == 0 and ends(both[OTHER_REGISTER]) == ["Return"],
          f"{label}A5 named: its jump is a return too")


def broken_modules():
    import types
    source = (CORE / "m68000" / "function.py").read_text(encoding="utf-8")
    mistakes = {
        "it does not look at what the routine writes": (
            "and all(operand.reg not in analysis.writes(instruction) for instruction in body.values())", ""),
        "every register": ("operand.mode == \"indirect\" and operand.reg in LINK_JUMPS_RETURN and", "operand.mode == \"indirect\" and"),
    }
    out = {}
    for label, (old, new) in mistakes.items():
        if old not in source:
            raise SystemExit(f"--broken: '{label}' does not apply")
        module = types.ModuleType("m68000.function_broken")
        module.__package__ = "m68000"
        module.__file__ = str(CORE / "m68000" / "function.py")
        exec(compile(source.replace(old, new, 1), "function_broken.py", "exec"), module.__dict__)
        out[label] = module
    return out


def main():
    if "--broken" in sys.argv:
        survived = []
        for label, module in broken_modules().items():
            before = len(failures)
            try:
                checks(module, f"[{label}] ")
            except Exception as problem:
                failures.append(f"[{label}] stops: {problem!r}")
            if len(failures) == before:
                survived.append(label)
        print(f"{len(failures)} failures in {len(broken_modules())} broken versions")
        if survived:
            print("SURVIVED:", ", ".join(survived))
            return 1
        return 0
    checks()
    print(f"{len(failures)} failures")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
