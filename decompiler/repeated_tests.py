"""memory.REPEATED_TESTS: in the functions it names, a test of a place of the state's nested in a test of the same place
the other way (if (game->eeprom.settings.free_play != 0u) { ... if (game->eeprom.settings.free_play == 0u) { ... } }),
with nothing between the two that writes the place or calls anything (no other code runs: an interrupt only does in a
call), never passes: its body goes. The structure writes such a test where the code that follows two ways is written
once for each, and the test there decides which way the original came by (check_game_start takes a credit only
without free play); the body is still there on the other way. A function it names with no such test, a test with an
else, or a place written or a call between the two stops the decompile."""
import re

OUTER = re.compile(r"(\t+)if \(([A-Za-z_][\w.>\[\]-]*) ([!=]=) 0u\)")
CALL = re.compile(r"\b(?!if\b|while\b|for\b|switch\b|return\b|sizeof\b)[A-Za-z_]\w*\(")


def stop(name, reason):
    raise SystemExit(f"REPEATED_TESTS: {name}: {reason}")


def block_end(lines, start, indent):
    """The line of the '}' that closes the block whose '{' is at 'start', at 'indent'."""
    for index in range(start + 1, len(lines)):
        if lines[index] == indent + "}":
            return index
    return None


def repeated_tests(text, name):
    """'text', the C of the function 'name', with the body of each test that repeats an enclosing one the other way
    taken out (the test too)."""
    lines = text.split("\n")
    taken = 0
    index = 0
    while index < len(lines):
        outer = OUTER.fullmatch(lines[index])
        if outer is None or index + 1 >= len(lines) or lines[index + 1] != outer.group(1) + "{":
            index += 1
            continue
        indent, place, test = outer.groups()
        end = block_end(lines, index + 1, indent)
        other = "==" if test == "!=" else "!="
        inner = f"{indent}\tif ({place} {other} 0u)"
        found = next((each for each in range(index + 2, end or index) if lines[each] == inner), None)
        if found is None:
            index += 1
            continue
        between = "\n".join(lines[index + 2:found])
        written = re.search(rf"(?<![\w.>]){re.escape(place)}\s*(?:[-+*/%&|^]|<<|>>)?=(?!=)|"
                            rf"(?:\+\+|--){re.escape(place)}\b|{re.escape(place)}(?:\+\+|--)|&{re.escape(place)}\b",
                            between)
        if written is not None:
            stop(name, f"{place} is written between its two tests")
        if CALL.search(between) is not None:
            stop(name, f"a call between the two tests of {place}: {CALL.search(between).group(0)}")
        if lines[found + 1] != indent + "\t{":
            stop(name, f"the test of {place} again has no body in braces")
        inner_end = block_end(lines, found + 1, indent + "\t")
        if inner_end is None or inner_end + 1 < len(lines) and lines[inner_end + 1] == indent + "\telse":
            stop(name, f"the test of {place} again has an else")
        del lines[found:inner_end + 1]
        taken += 1
        index += 1
    if not taken:
        stop(name, "no test of a place nested in a test of the same place the other way")
    return "\n".join(lines)
