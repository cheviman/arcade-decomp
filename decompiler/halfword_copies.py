"""A record of the game's state copied a halfword at a time to or from an array of halfwords, field by field.

memory.STATE_HALFWORD_COPIES ({structure: halfwords}): a move_halfwords(address_of(&...), address_of(&...), count) between
a member of that structure and a value of an array of uint16_t, which the original makes over the record's bytes (the
V70 keeps them lowest byte first: halfword i holds bytes 2i and 2i+1, byte 2i the low one), is a call of one of the two
functions of the structure this module writes for projection.c: STRUCT_from_halfwords(&record, &halfwords[...]) where
the record is the destination, STRUCT_to_halfwords(&record, &halfwords[...]) where the halfwords are, each field by its
value, right whatever the host's order, and no address of the board's (OutRunners' link-up keeps the ten course records
of the bookkeeping in a race record's state while the cabinets link up: race_state_from_halfwords(&race->state,
&shared->bookkeeping[bookkeeping_course_records])). A move of another count of a structure's halfwords, one between a
record of it and something that is no array of halfwords, halfwords that split a field other than a word in its two
halves or two bytes, or a structure the option names that no move takes, stops the decompile."""
import re

from . import memory, pointers
from .record_copies import owners


def stop(option, name, reason):
    raise SystemExit(f"{option}: {name}: {reason}")


def check(ram_h):
    """The option's structures and the halfwords of each, against the state's."""
    for struct, count in sorted(memory.STATE_HALFWORD_COPIES.items()):
        if struct not in pointers.STRUCTS:
            stop("STATE_HALFWORD_COPIES", struct, f"no struct {struct}")
        if 2 * count > pointers.STRUCTS[struct]:
            stop("STATE_HALFWORD_COPIES", struct,
                 f"0x{count:X} halfwords of a struct {struct} of 0x{pointers.STRUCTS[struct]:X} bytes")


def members_of(ram_h, struct):
    """The names ram.h declares of a structure (struct race_state race->state, a member of the state's)."""
    return {found.group(1) for found in re.finditer(rf"^\s*struct {struct} (\w+);", ram_h, re.M)}


def converters(layouts):
    """ram.h's prototypes and projection.c's lines of the two functions memory.STATE_HALFWORD_COPIES needs:
    STRUCT_from_halfwords, the record's first halfwords from the V70's halfwords of them, and STRUCT_to_halfwords, the
    halfwords from the record's fields, a value's lowest byte first."""
    prototypes, lines = [], []
    for struct, count in sorted(memory.STATE_HALFWORD_COPIES.items()):
        bytes_of = owners(layouts, struct)
        from_prototype = f"void {struct}_from_halfwords(struct {struct} *record, const uint16_t *halfwords)"
        to_prototype = f"void {struct}_to_halfwords(const struct {struct} *record, uint16_t *halfwords)"
        froms, tos = [], []
        index = 0
        while index < count:
            at = index * 2
            member, first, width, _ = bytes_of[at]
            if width == 4 and first == at:
                if at + 4 > count * 2:
                    stop("STATE_HALFWORD_COPIES", struct,
                         f"0x{count:X} halfwords of a struct {struct}, which end inside a field")
                froms.append(f"\trecord->{member} = halfwords[0x{index:X}] "
                             f"+ halfwords[0x{index + 1:X}] * 0x10000u;")
                tos += [f"\thalfwords[0x{index:X}] = record->{member} & 0xFFFFu;",
                        f"\thalfwords[0x{index + 1:X}] = record->{member} >> 16;"]
                index += 2
                continue
            if width == 2 and first == at:
                froms.append(f"\trecord->{member} = halfwords[0x{index:X}];")
                tos.append(f"\thalfwords[0x{index:X}] = record->{member};")
                index += 1
                continue
            if width == 1 and first == at:
                second, second_first, second_width, _ = bytes_of[at + 1]
                if second_width == 1 and second_first == at + 1:
                    froms += [f"\trecord->{member} = halfwords[0x{index:X}] & 0xFFu;",
                              f"\trecord->{second} = halfwords[0x{index:X}] >> 8;"]
                    # (a signed low byte would carry its sign into the high one: its own 8 bits)
                    low = f"(record->{member} & 0xFFu)" if bytes_of[at][3] else f"record->{member}"
                    tos.append(f"\thalfwords[0x{index:X}] = {low} | record->{second} << 8;")
                    index += 1
                    continue
            stop("STATE_HALFWORD_COPIES", struct,
                 f"halfword 0x{index:X} is no field, two bytes or a word's half of struct {struct}")
        prototypes.append(from_prototype + ";")
        prototypes.append(to_prototype + ";")
        lines += [f"/* a struct {struct}'s first 0x{count:X} halfwords from the halfwords the V70 keeps of them "
                  "(a value's",
                  "   lowest byte first): each field whatever the host's order (memory.STATE_HALFWORD_COPIES) */",
                  from_prototype, "{"]
        lines += froms + ["}", ""]
        lines += [f"/* the halfwords the V70 keeps of a struct {struct}'s first 0x{count:X} halfwords, from its "
                  "fields,",
                  "   whatever the host's order (memory.STATE_HALFWORD_COPIES) */",
                  to_prototype, "{"]
        lines += tos + ["}", ""]
    return prototypes, lines


USED = set()


def rewrite(text, name, ram_h):
    """The function's moves of a record's halfwords to or from an array of halfwords, as the record's converters."""
    option = "STATE_HALFWORD_COPIES"
    move = re.compile(r"^(\s*)move_halfwords\(address_of\(&(.+?)\), address_of\(&(.+?)\), "
                      r"(0x[0-9A-F]+|\d+)u\);$", re.M)
    halfwords = re.compile(r"^(.+(?:->|\.))?(\w+)\[[^\[\]]+\]$")

    def side_is(text, struct, members):
        return re.fullmatch(rf"^.+(?:->|\.)(?:{'|'.join(members)})$", text) is not None

    def replace(found):
        indent, destination, source, number = found.groups()
        count = int(number, 0)
        for struct, wanted in sorted(memory.STATE_HALFWORD_COPIES.items()):
            members = members_of(ram_h, struct)
            if not members:
                continue
            record_to, record_from = side_is(destination, struct, members), side_is(source, struct, members)
            half_to = halfwords.fullmatch(destination)
            half_from = halfwords.fullmatch(source)
            half_to = half_to is not None and re.search(rf"\buint16_t {half_to.group(2)}\[", ram_h) is not None
            half_from = half_from is not None and re.search(rf"\buint16_t {half_from.group(2)}\[", ram_h) is not None
            if record_to and half_from:
                if count != wanted:
                    stop(option, name, f"a move of 0x{count:X} halfwords of a struct {struct}, not its 0x{wanted:X}")
                USED.add(struct)
                return f"{indent}{struct}_from_halfwords(&{destination}, &{source});"
            if record_from and half_to:
                if count != wanted:
                    stop(option, name, f"a move of 0x{count:X} halfwords of a struct {struct}, not its 0x{wanted:X}")
                USED.add(struct)
                return f"{indent}{struct}_to_halfwords(&{source}, &{destination});"
            if record_to and not half_from:
                stop(option, name, f"a move of {struct}'s halfwords to or from {source}, no array of halfwords")
            if record_from and not half_to:
                stop(option, name, f"a move of {struct}'s halfwords to or from {destination}, no array of halfwords")
        return found.group(0)

    return move.sub(replace, text)


def check_used():
    """Every structure of the option has a move of its halfwords to or from an array of halfwords."""
    for struct in sorted(memory.STATE_HALFWORD_COPIES):
        if struct not in USED:
            stop("STATE_HALFWORD_COPIES", struct, "no move of its halfwords to or from an array of halfwords")