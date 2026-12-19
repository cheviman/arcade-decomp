"""memory.STATE_WHICH_BLOCKS: structures of the state's with more than one block in STATE_BLOCKS (the two screens), whose
blocks the code tells apart by bits of their addresses: V = address_of(P) >> N; then V = V & M; (init_screen's
index = address_of(screen) >> 16; index = index & 1u;), where P is a pointer to one of those blocks (the context's
pointer named after the structure, or a pointer of the function's own to it). The C says which block it is, with the
number the original's address gives each (index = screen == &game->screen_1 ? 0u : 1u;). The numbers must tell the
blocks apart; a structure of the option's that no function's C tells so stops the decompile."""
import re

from . import memory

SHIFTED = re.compile(r"^(\t+)(\w+) = address_of\((\w+)\) >> (\d+);$")


def stop(reason):
    raise SystemExit(f"STATE_WHICH_BLOCKS: {reason}")


def blocks(struct):
    """[(member, address)] of the blocks of 'struct' in STATE_BLOCKS, by their addresses."""
    return sorted(((member, address) for address, member, kind, count in memory.STATE_BLOCKS
                   if kind == struct and count == 1), key=lambda block: block[1])


def check(emitter):
    """Checks the option's structures against STATE_BLOCKS and keeps them in the emitter."""
    emitter.which_blocks_used = set()
    for struct in sorted(memory.STATE_WHICH_BLOCKS):
        if len(blocks(struct)) < 2:
            stop(f"struct {struct} has no two blocks of its own in STATE_BLOCKS")


def number(value):
    return f"{value}u" if value < 10 else f"0x{value:X}u"


def rewrite(text, name, emitter):
    """The function's C with the blocks told apart by which one the pointer is (the module's docstring)."""
    lines = text.split("\n")
    for index in range(len(lines) - 1):
        found = SHIFTED.match(lines[index]) if lines[index] is not None else None
        if found is None or lines[index + 1] is None:
            continue
        indent, value, pointer, shift = found.groups()
        masked = re.fullmatch(rf"{indent}{value} = {value} & (0x[0-9A-F]+|\d+)u;", lines[index + 1])
        if masked is None:
            continue
        struct = next((struct for struct in sorted(memory.STATE_WHICH_BLOCKS)
                       if pointer == struct or re.search(rf"^\tstruct {struct} \*{pointer} = NULL;$", text, re.M)),
                      None)
        if struct is None:
            continue
        mask = int(masked.group(1), 0)
        numbers = [((address >> int(shift)) & mask, member) for member, address in blocks(struct)]
        if len({value_ for value_, _member in numbers}) != len(numbers):
            stop(f"{name}: the blocks of struct {struct} have the same bits of their addresses "
                 f"(>> {shift}, & 0x{mask:X})")
        told = " : ".join([f"{pointer} == &{memory.STATE}->{member} ? {number(value_)}"
                           for value_, member in numbers[:-1]] + [number(numbers[-1][0])])
        lines[index:index + 2] = [f"{indent}{value} = {told};", None]
        emitter.which_blocks_used.add(struct)
    return "\n".join(line for line in lines if line is not None)


def check_used(emitter):
    """Each structure of the option's told apart by some function's C."""
    for struct in sorted(memory.STATE_WHICH_BLOCKS):
        if struct not in emitter.which_blocks_used:
            stop(f"no function tells the blocks of struct {struct} apart by their addresses")
