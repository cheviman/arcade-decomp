# license:BSD-3-Clause
# copyright-holders:Sebastian Toyos
"""
Name:        untime.py
Description: the sound program's C without the processor's time: the same text with its timing calls taken out
Version:     0.1.0
Created:     22-12-2026
Modified:    22-12-2026
Author:      Sebastian Toyos

The C with the time (z80_block, z80_cycles and where interrupts are let in: interrupts_on and off) is what the reference
comparison runs, exact at the original's cycles. A game whose program runs at fixed rates keeps the C without it
(game_profile.SOUND_TIME_CALLS = False; --timed writes the other). The two differ in those lines and in what they leave
empty (an "else" or a pair of braces with nothing left in it), so the second is made from the first's text, and
tools/check_untimed.py says so again from the files.
"""
import re

# (and, by name, what the original does past the end of its voices, which only takes its time: the comparison's runtime
# reads its bytes there, and nothing in them can give an event: tools/sound_rewrites.py)
PAST_THE_VOICES = ("retune_past_voices", "vibrato_past_voices")
CALL = re.compile(r"\s*(?:z80_block|z80_cycles|interrupts_on|interrupts_on_after_block|interrupts_off|"
                  + "|".join(PAST_THE_VOICES) + r")\([^;{}]*\);(?:\s*/\*.*\*/)?$")


def negated(condition):
    """'condition' the other way round."""
    same = re.match(r"([\w\->.\[\] &]+|\([^()]*\)) (==|!=) ([\w\->.\[\]]+)$", condition)
    if same:
        return f"{same[1]} {'!=' if same[2] == '==' else '=='} {same[3]}"
    if re.match(r"!?[\w\->.\[\]]+$", condition):
        return condition[1:] if condition.startswith("!") else "!" + condition
    return f"!({condition})"


def empty_if(lines, at, end):
    """lines[at] is an "if" whose body, up to lines[end], has nothing left: its else is what is left, the other way
    round; with none, the whole goes (its condition only reads)."""
    head = re.match(r"(\t*)if \((.*)\)$", lines[at])
    if not head:
        raise SystemExit(f"SOUND_TIME_CALLS: nothing is left under: {lines[at].strip()}")
    if end < len(lines) and lines[end].strip() == "else":
        lines[at:end + 1] = [f"{head[1]}if ({negated(head[2])})"]
    elif re.search(r"\w\(", head[2]):
        raise SystemExit(f"SOUND_TIME_CALLS: nothing is left under a condition that calls: {head[2]}")
    else:
        del lines[at:end]


def strip(text):
    """'text' without its timing calls; what they were the whole of goes with them."""
    lines = text.split("\n")
    at = 0
    while at < len(lines):
        if not CALL.match(lines[at]):
            at += 1
            continue
        above = lines[at - 1].strip() if at else ""
        del lines[at]
        if above == "else":
            del lines[at - 1]    # (an else whose one statement was the call)
            at -= 1
        elif re.match(r"if \(.*\)$", above):
            empty_if(lines, at - 1, at)
            at -= 1
        elif re.match(r"(?:else if|for|while) \(.*\)$", above):
            raise SystemExit(f"SOUND_TIME_CALLS: a call is the one statement under: {above}")
    # braces with nothing left in them
    at = 0
    while at + 1 < len(lines):
        if lines[at].strip() == "{" and lines[at + 1].strip() == "}" and lines[at] != "{":    # (a function's may be)
            above = lines[at - 1].strip() if at else ""
            if re.match(r"for \((?:u?int\d+_t )?(\w+) = 0u; \1 < \w+; \1\+\+\)$", above):    # (a delay: its turns did only take time)
                del lines[at - 1:at + 2]
                at = 0
                continue
            if above == "else":
                del lines[at - 1:at + 2]
            else:
                lines[at:at + 2] = []
                if not re.match(r"if \(.*\)$", above):
                    raise SystemExit(f"SOUND_TIME_CALLS: braces left empty under: {above}")
                empty_if(lines, at - 1, at)
            at = 0
            continue
        at += 1
    return "\n".join(lines)
