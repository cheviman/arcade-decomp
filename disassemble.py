"""
Name:        disassemble.py
Description: recursive-descent disassembly of the V70 program into a listing and a coverage report
Version:     0.1.0
Created:     11-10-2026
Modified:    28-12-2026
Author:      Sebastian Toyos

Usage: python tools/disassemble.py [rom folder or .zip] [--trace executed.txt ...]   (default ROM: rom/)
Writes build/listing/orunners.s and build/listing/report.txt.

--trace adds the addresses a real run executed (system32/reference/s32ref --trace) as entry points
and checks them against the static analysis: an executed address that falls inside a statically
decoded instruction means one of the two readings is wrong, and it is reported.

Starts at the entry points in symbols.txt and follows every branch, call and jump whose
target can be known without running the game. Whatever is never reached stays as data.
On top of plain flow it understands two patterns the game uses everywhere:
  - branch tables: "jmp table[PC](R0)" lands on a run of "br" instructions (with "nop" padding; the
    first may be a conditional branch, on a flag the code before the jump sets)
  - pointer tables: "mov.w table[PC](R0), R0" followed by "jsr [R0]" reads a table of addresses
  - code pointer slots: "movea.b func[PC], 1C[R20]" (or an absolute "movea.b func, 1C[R11]") stores
    a handler that "jsr [1C[R20]]" calls; "mov.w table[PC](R3), 4[R21]" stores one of a table of them
  - a table entry loaded into a register some instructions before "jsr [R0]" (OutRunners, 00EAEE), as
    long as nothing in between writes the register or calls
A stored or tabled address is accepted as code only if a trial decode of it is clean.
"""
import re
import sys
from collections import deque
from dataclasses import dataclass
from pathlib import Path
from typing import NamedTuple

TOOLS = Path(__file__).resolve().parent
sys.path.insert(0, str(TOOLS))
import game_profile  # noqa: E402  (the game's: its root, its ROM set, its settings)
ROOT = game_profile.ROOT
from v60 import disassembler as dis  # noqa: E402

SYMBOL_KINDS = ("func", "code", "data", "fill")    # (fill: bytes no code or data is, 'ADDRESS fill BYTES')
FORK = -1                       # a record kind (kinds=) that ends its array with a table of arrays
STACK_POINTER = 31
MAX_RECORDS = 4096
CODE_CHIPS = game_profile.rom.PROGRAM_AREAS[:2]


@dataclass(frozen=True)
class Layout:
    """Where a data table holds code addresses (symbols.txt: record=, count=, end=, code=, data=, lists=, pointers=)."""
    record: int                 # bytes per record
    code: tuple                 # (offset inside each record, base): a 32-bit code address when base is None,
                                # else a 16-bit offset from base
    count: int | None = None    # records per array ...
    first: int = 0              # (the first record's number: negative where a signed index also reads before the table)
    prefixed: bool = False      # ... or: a record count comes before the records ...
    prefix_bytes: int = 2       # how long that count is: 2 (count=prefix) or 4 (count=prefix32, bytes32)
    prefix_in_bytes: bool = False  # the count is the records' length in bytes (count=bytes32)
    end: int | None = None      # ... or: the array ends with this word where the next record would start
    end_bytes: int = 2          # how long that end mark is: 2 (end=FFFF) or 4 (end=FFFFFFFF, a whole end record)
    lists: int | None = None    # the table is this many 16-bit offsets, from its own address, to such arrays
    pointers: int | None = None  # the table is this many 32-bit addresses of such arrays
    data: tuple = ()             # offsets of 32-bit fields that hold the address of data the record goes with
    kinds: tuple | None = None   # (offset, {value: length, 0 or FORK}): a 16-bit field picks each record's
                                 # length, 0 for the record that ends the array (its own first offset + 2
                                 # bytes), FORK for one that ends it with a table of addresses of arrays
                                 # (as many as fit before the first of them) that go on from there


class Symbol(NamedTuple):
    kind: str
    name: str
    layout: Layout | None = None
    calls: str | None = None     # code: the computed call there goes to the code of this described table


def parse_code_fields(text, where):
    """'8,12' or '2:973B4': field offsets, each with the base its 16-bit offset is added to, if any"""
    fields = []
    for field in text.split(","):
        offset, _, base = field.partition(":")
        try:
            fields.append((int(offset), int(base, 16) if base else None))
        except ValueError:
            raise SystemExit(f"{where}: bad code field '{field}'") from None
    return tuple(fields)


def parse_offsets(text, where):
    """'8,12': field offsets"""
    try:
        return tuple(int(offset) for offset in text.split(","))
    except ValueError:
        raise SystemExit(f"{where}: bad field offsets '{text}'") from None


def parse_layout(attributes, where):
    """Layout from 'key=value' attributes: sizes, offsets and counts in decimal, the end mark and bases in
    hexadecimal (an end mark of more than four digits is 32 bits long)"""
    values = {}
    for attribute in attributes:
        name, _, value = attribute.partition("=")
        if name not in ("record", "count", "end", "code", "data", "lists", "pointers", "kinds", "first") or not value:
            raise SystemExit(f"{where}: unknown layout attribute '{attribute}'")
        values[name] = value
    ends = ("count" in values) + ("end" in values) + ("kinds" in values)
    if "record" not in values or ("code" not in values and "data" not in values) or ends != 1:
        raise SystemExit(f"{where}: a layout needs record=, code= or data=, and one of count=, end= or kinds=")
    kinds = None
    if "kinds" in values:
        offset, _, choices = values["kinds"].partition(":")
        lengths = {}
        for choice in choices.split(","):
            kind, _, length = choice.partition("=")
            lengths[int(kind, 16)] = 0 if length == "end" else FORK if length == "fork" else int(length)
        kinds = (int(offset), lengths)
    if "lists" in values and "pointers" in values:
        raise SystemExit(f"{where}: lists= and pointers= do not go together")
    prefixed = values.get("count") in ("prefix", "prefix32", "bytes32")
    first = int(values.get("first", "0"))
    if first > 0 or first and ("count" not in values or prefixed):
        raise SystemExit(f"{where}: first= is 0 or negative, with a count=")
    return Layout(record=int(values["record"]),
                  code=parse_code_fields(values["code"], where) if "code" in values else (),
                  count=int(values["count"]) if "count" in values and not prefixed else None,
                  first=first,
                  prefixed=prefixed,
                  prefix_bytes=4 if values.get("count") in ("prefix32", "bytes32") else 2,
                  prefix_in_bytes=values.get("count") == "bytes32",
                  end=int(values["end"], 16) if "end" in values else None,
                  end_bytes=4 if len(values.get("end", "")) > 4 else 2,
                  lists=int(values["lists"]) if "lists" in values else None,
                  pointers=int(values["pointers"]) if "pointers" in values else None,
                  data=parse_offsets(values["data"], where) if "data" in values else (),
                  kinds=kinds)


NAME_KINDS = ("var", "io", "table", "struct", "field", "register", "scoped", "param", "result", "local", "port",
              "file", "anchor", "comment", "elements", "constant", "window", "task", "unread", "exit", "member",
              "variant", "handback", "alias", "top", "self", "flag",
              "describe")                     # names for the decompiled C (load_names; file lines:
                                              # decompile.source_files)


def load_symbols(path):
    """Read symbols.txt: {canonical address: Symbol(kind, name, layout)} for the program ROM. The lines
    that name variables, hardware, tables and structures are for the decompiler (load_names)."""
    symbols = {}
    for number, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
        line = line.split("#", 1)[0].strip()
        if not line:
            continue
        parts = line.split()
        if parts[0] in NAME_KINDS or (len(parts) > 1 and parts[1] in NAME_KINDS):
            continue
        if len(parts) < 3 or parts[1] not in SYMBOL_KINDS:
            raise SystemExit(f"{path.name}:{number}: expected 'ADDRESS KIND NAME' with KIND in {SYMBOL_KINDS}")
        calls = None
        if len(parts) == 4 and parts[1] == "code" and parts[3].startswith("calls="):
            calls = parts[3].partition("=")[2]
            parts = parts[:3]
        if len(parts) > 3 and parts[1] != "data":
            raise SystemExit(f"{path.name}:{number}: only data symbols take a layout (code ones, calls=TABLE)")
        address = game_profile.rom.canonical_address(int(parts[0], 16))
        if address is None:
            raise SystemExit(f"{path.name}:{number}: {parts[0]} is not in the program ROM")
        layout = parse_layout(parts[3:], f"{path.name}:{number}") if len(parts) > 3 else None
        symbols[address] = Symbol(parts[1], parts[2], layout, calls)
    return symbols


VALUE_TYPES = ("u8", "s8", "u16", "s16", "u32", "s32")


class Variant(NamedTuple):
    """A case of a record of the program ROM's whose size depends on the number one of its members holds ('variant'
    lines): how long it is, and what picks it."""
    size: int            # bytes, from the record's start
    member: str | None   # the member every record has whose number says the record is of this case ...
    low: int             # ... from this number ...
    high: int            # ... to this one
    after: str | None    # ... or the case the record of this one follows (nothing in it says so)
    end: bool            # nothing follows the record


class Names(NamedTuple):
    """The names symbols.txt gives the decompiled C besides functions and labels."""
    variables: dict     # work RAM address -> (name, type)
    hardware: dict      # address -> (name, type)
    tables: dict        # program ROM address -> (name, element type)
    structs: dict       # name -> size
    fields: dict        # (struct, offset) -> (name, type)
    registers: dict     # register number -> name, for the registers the whole program shares
    targets: dict       # (struct, offset) or ("global", address) -> (struct it points at, bits): a u32
                        # holds its address, a u16 the low half of it (a link in the work RAM page)
    scoped: dict        # (struct, family) -> {offset: (name, type)}: fields that mean one thing only in the
                        # code of one family of functions (an object type's own variables)
    params: dict        # (function name, register number) -> name of what the function takes or hands back
                        # in that register
    overlays: dict      # (struct or "global", offset or address, bits) -> (name, type): a narrower name for
                        # the first bytes of a field or variable (the low half of a 16.16 value)
    locals: dict        # (function name, address of the instruction that writes it or "entry", "rN" or "tN")
                        # -> the name of the local variable
    ports: dict         # I/O port number -> name (a processor with ports of its own: the Z80)
    param_structs: dict  # (function name, register number) -> the structure the parameter points at
    results: dict       # (function name, register number) -> name of what a function nothing calls hands back
    local_structs: dict  # (function name, WHERE, "rN") -> the structure the local variable points at
    rom_structs: set     # the structures that are records of the program ROM ('struct NAME SIZE rom'): read
                         # through rom(), never written
    scoped_targets: dict  # (struct, family, offset) -> (what it points at, bits): a scoped field that holds a
                          # pointer, as that family's code reads it
    scoped_overlays: dict  # (struct, family) -> {(offset, bits): (name, type)}: a narrower name a family gives
                           # the first bytes of one of its fields
    anchors: dict       # work RAM address -> (variable, offset): where a structure would be whose field at
                        # 'offset' is the variable (a list's head), as the code that walks the list starts there
    comments: dict      # function name -> what the C says above it (comment lines)
    arrays: dict        # name -> element type: values of the program ROM a pointer walks one at a time
                        # ("elements" lines: a structure of one field the C reads as an array, NAME(p)[i])
    record_tables: dict  # program ROM address -> (name, structure or array): a table of records the code
                         # reads by index (name[i].field)
    field_arrays: dict  # (struct, offset) -> how many elements the field holds (TYPE[N]), or None for an
                        # array that goes on past the record's end (TYPE[])
    constants: dict     # (function name, value) -> the name the C gives that number in the function


    tasks: set          # functions a task starts at: the runtime runs them by address (task lines)
    counts: dict        # address -> how many elements the variable or table there has (NAME[COUNT])
    unread: set         # (function name, register number): a register the function reads before it sets it
                        # only on a path the game never takes (unread lines): it starts at 0 there
    board_structs: set  # the structures (and arrays of values) in a memory of the board the code reads and
                        # writes as plain memory ('struct NAME SIZE board', 'elements NAME TYPE board'): the
                        # video RAM, the sprite RAM, the RAM the sound program shares
    scoped_arrays: dict  # (struct, family, offset) -> how many elements a family's field holds when it is an
                         # array ('scoped STRUCT FAMILY OFFSET NAME TYPE[N]'), read ->view.name[i]
    members: dict = None  # (struct, offset) -> (name, structure, count): structures inside another one, which
                          # its declaration holds as its member ('member' lines)
    record_arrays: dict = None  # (struct, offset) -> the structure of the records that follow a record of the
                                # program ROM's at its end ('field STRUCT OFFSET NAME STRUCT2[]': a palette list's
                                # entries after its length), which its assets lay out; the C reads them by their
                                # own pointers
    target_arrays: set = None   # the (struct, offset) or ("global", address) of targets that point at an array of
                                # their structure's records ('... u32 STRUCT[]': a car's torque curve, its points up
                                # to the one that closes it), which its assets lay out; the C reads them as STRUCT
    unaligned: set = None       # the arrays of values ('elements NAME TYPE [REGION] unaligned') the program keeps at
                                # addresses that are not a multiple of their width and reads there whole (a list of
                                # halfwords at an odd address in a table's piece): the C reads them through a type of
                                # alignment 1 (unaligned_int16...), which any processor reads where they are
    windows: dict = None    # (function name, low, high) -> (macro, its other arguments): the function's
                            # unsigned test of a value against that range, as the runtime's
                            # MACRO(value, ...) (window lines)
    record_array_names: dict = None  # (struct, offset) -> the name of the record_arrays' field ('field STRUCT OFFSET
                                     # NAME STRUCT2[]'): the C reads the records through it (crash_physics->crash_entries)
    handbacks: dict = None  # (function name, register number) -> (name, structure or None): a register the function
                            # takes as one value and hands back as another ('handback FUNCTION RN NAME [STRUCT]'):
                            # what comes in is a parameter by value (its param line's name), what goes out a result
                            # of its own, NAME, a pointer to STRUCT where one is given (race_car_put_frame's R13: the
                            # palette's number in, the palette's words out)
    variants: dict = None   # structure -> {case: Variant}: the records of several sizes ('variant' lines: a stream of
                            # commands); their fields are the ones every record has
    variant_fields: dict = None  # (structure, case) -> {offset: (name, type, count or None, target or None)}: the
                            # members of a case ('field STRUCT.CASE OFFSET NAME TYPE')
    aliases: dict = None    # (struct, family, offset) -> (name, structure): another name for a family's 32-bit field,
                            # a link to another kind than the field's own name's, which it holds at other times ('alias'
                            # lines)
    tops: dict = None       # (struct, offset) -> the name of the byte on top of the 24-bit link there ('top' lines)
    selfs: dict = None      # (struct, offset) -> (name, structure): the halfword there is how many bytes from its own
                            # place a record of the structure is, the pointer to which is 'name' ('self' lines)
    closed_lists: set = None    # the arrays of links that end with a 0, right after which one more record of the kind
                                # they lead to lies ('elements ... closed')
    scoped_members: dict = None  # (struct, family, offset) -> (name, structure, count): structures inside a family's
                                 # view ('scoped STRUCT FAMILY OFFSET NAME INNER[N]'), whose fields are the family's
                                 # (scoped) as NAME[i].FIELD
    carried_seeds: dict = None  # (function name, register number) -> name of what the function hands from one routine
                                # it runs to the next in that register ('register a5 NAME FUNCTION': the object loop)
    flags: dict = None      # (function name, flag) -> the name of the function's variable for that flag of the CPU
                            # ('flag FUNCTION cy NAME': what the carry says there, "found", "done")
    descriptions: dict = None    # a header's datum, by its path in the C -> what the C says beside it (describe lines)


def load_names(path, registers=None):
    """Read the var, io, table, struct and field lines of symbols.txt:
        ADDRESS  var    NAME  TYPE [STRUCT]  a variable in work RAM (TYPE: u8 s8 u16 s16 u32 s32); NAME[COUNT]:
                                         an array of COUNT of them, which the C reads as NAME[n]
        ADDRESS  io     NAME  TYPE       a hardware register
        ADDRESS  table  NAME  TYPE [STRUCT]  data in the program ROM the code reads by index, TYPE per element;
                                         NAME[COUNT]: COUNT of them, which the C reads from any element
                                         (steer_frames_by_steering[64 + steering], from its middle)
        ADDRESS  table  NAME  STRUCT     a table of the program ROM's records (a structure or an array
                                         "rom", or elements), read by index: name[i].field
        struct   NAME   SIZE             a structure in work RAM (SIZE in hexadecimal)
        struct   NAME   SIZE rom         a record of the program ROM (read through rom(), never written)
        struct   NAME   SIZE board       a structure in a memory of the board the code uses as plain memory
                                         (the video RAM, the sprite RAM, the sound program's RAM: board())
        elements NAME   TYPE [REGION] [unaligned] [STRUCT] [closed]  values a pointer walks (TYPE each), in the
                                         program ROM, or with REGION in the work RAM ("ram") or a memory of
                                         the board ("board"): what is read or written through one is
                                         NAME(p)[i] (STRUCT: what each value points at); "unaligned" where the
                                         program keeps them at addresses that are not a multiple of their
                                         width (the C's type for them has an alignment of 1); "closed" for
                                         links to records of STRUCT that end with a 0, right after which one
                                         more record of STRUCT lies, where the code goes on from the walk
        field    STRUCT OFFSET NAME TYPE [STRUCT]  one of its fields (OFFSET in hexadecimal); TYPE[N] (N in
                                         hexadecimal) an array of N in the record, TYPE[] (a record of the
                                         program ROM) one that goes on past the record's end, read
                                         STRUCT(p)->name[i]
        member   STRUCT OFFSET NAME INNER[N]  structures INNER inside STRUCT, from OFFSET (N of them, in
                                         hexadecimal; one without [N]): the declaration of STRUCT holds them
                                         as its member NAME, with the fields STRUCT names in their bytes
    A second var or field at the same place with another width names the first bytes of the wider one
    (x_fraction, the low half of the 16.16 x).
        variant  STRUCT CASE SIZE WHICH [end]  a case of the records of STRUCT, of the program ROM's, whose
                                         size depends on the case (SIZE in hexadecimal; the struct line's is
                                         the size of what every record has, its own fields). WHICH is
                                         MEMBER=N or MEMBER=LOW:HIGH (decimal), the numbers of the member
                                         every record has that say it is of this case, or after=CASE: what
                                         follows a record of CASE, which nothing in it says. "end": nothing
                                         follows it. 'field STRUCT.CASE OFFSET NAME TYPE [STRUCT]' is a
                                         member of the case; one named "next", a u32 to STRUCT, holds where
                                         the stream goes on (a jump). Where the loader makes such a kind
                                         native (memory.ROM_LINK_RECORDS) the C has one struct with the
                                         members of all the cases and "next", the record that follows;
                                         param and local lines give a pointer to one whose case is known as
                                         STRUCT.CASE (STRUCT.CASE.CASE: the next one's too)
    A struct name after the type says the value points at one: a u32 its address, a u16 the low half of
    it (the game links its structures in the work RAM page by 16-bit addresses); "rom" after a u32 says it
    points into the program ROM. STRUCT.FAMILY (object.eggman_scene) says which family's structure it is:
    what is read through it reads as that family's code reads its own (its scoped fields).
        alias    object FAMILY OFFSET NAME STRUCT  another name for a family's 32-bit field (a scoped line)
                                         that holds a link to another kind at other times: NAME is a link to
                                         STRUCT. The C has the two where memory.ROM_ALIASES says when the
                                         field holds which; it says nothing otherwise
        top      STRUCT OFFSET NAME      the 32-bit link of STRUCT at OFFSET has only 24 bits, and the byte on
                                         top of it is another member, NAME. Where the loader makes such a kind
                                         native (memory.ROM_LINK_RECORDS) the C has both members; it says
                                         nothing otherwise
        register RN     NAME             a register the whole program shares (a global variable in C); on the 68000
                                         (by its name: register d7 NAME) what code leaves in it for later code
                                         to read (decompiler/carried.py), the parts no routine sets first
        register RN     NAME FUNCTION    what FUNCTION hands in the register from one routine it runs to the next
                                         (the object loop), a global variable of its own
        scoped   STRUCT FAMILY OFFSET NAME TYPE [STRUCT]  (TYPE[N]: an array of N) a field as the functions whose names start with
                                         FAMILY use it, in the structure their code runs on (a structure or
                                         "rom": what it holds points at one); with "global" for STRUCT and
                                         an address for OFFSET, work RAM as they use it
        param    FUNCTION RN NAME [STRUCT]  what a function takes or hands back in register RN (a structure:
                                         what it takes there points at one; "rom": into the program ROM)
        result   FUNCTION RN NAME [STRUCT]  what a function nothing calls hands back in register RN (no
                                         caller says it: the ones that do call get it from what they read)
        local    FUNCTION WHERE RN NAME [STRUCT]  the local variable of FUNCTION that holds what the
                                         instructions at WHERE (addresses separated by commas) write in
                                         register RN (a call: what it hands back in RN); "entry" in WHERE is
                                         what RN holds when the function starts; a structure: what it holds
                                         points at one; "none": at no structure, though one starts where it
                                         points (memory the code works on whatever is there)
        local    FUNCTION WHERE TN NAME  likewise the N-th value the instruction at WHERE reads or works
                                         out on its way (t1: what a read-modify-write instruction read)
        local    FUNCTION WHERE SN NAME  the stack slot N bytes (hexadecimal) below where SP stood when the
                                         function started, by the instructions at WHERE that store to it
        ADDRESS  port   NAME             an I/O port
        ADDRESS  anchor VARIABLE OFFSET  the address a list walk starts from: a structure there would have
                                         VARIABLE (the list's head) as its field at OFFSET (the link the walk
                                         follows), so the C writes it as VARIABLE's address less OFFSET
        comment  FUNCTION TEXT           what the C says about the function, in a /* */ block above it
        describe PATH TEXT               what a header's datum holds, in a /* */ beside it (decompiler/data_comments.py):
                                         struct.NAME a structure, NAME.FIELD, NAME.FAMILY, NAME.FAMILY.FIELD, NAME.pad_
                                         the bytes of it without a name, or a table's or variable's NAME; TEXT
                                         is the rest of the line, '#' and all
        constant FUNCTION VALUE NAME     a number the function uses (VALUE in hexadecimal), by name: a
                                         divisor, a count, a code the program compares with; NAME(ARGS)
                                         is a macro of the runtime's (its value VALUE in the original, a
                                         port's own in a build of its), which ram.h does not define
        window   FUNCTION LOW HIGH MACRO ARG...   the function's unsigned test of a 16-bit value against
                                         the range LOW-HIGH (HIGH not in it; hexadecimal) written as the
                                         runtime's MACRO(value, ARG, ...) (!MACRO when the test is that the
                                         value is outside): a screen's edges a port's wider screen moves
        task     FUNCTION                a task starts there, from an interrupt frame the game writes (the
                                         runtime runs it by its address)
        unread   FUNCTION RN             the function reads RN before it sets it only on a path the game
                                         never takes (the comment says why): RN is no input of it, and
                                         starts at 0 there, as an input no caller sets does
        exit     FUNCTION ADDRESS        the function (a "func" line in the middle of code) goes back to the
                                         code that runs it where it jumps to ADDRESS: that jump is its
                                         return, and a jump into it is a call and then a jump to ADDRESS
    'registers' ({name: number}) lets param and local lines name a register by its name (hl, iy) on a
    processor whose registers have names; RN works on any."""
    names = Names({}, {}, {}, {}, {}, {}, {}, {}, {}, {}, {}, {}, {}, {}, {}, set(), {}, {}, {}, {}, {}, {}, {}, {},
                  set(), {}, set(), set(), {}, {}, {}, set(), set(), {}, {}, handbacks={}, variants={},
                  variant_fields={}, aliases={}, tops={}, selfs={}, closed_lists=set(), scoped_members={},
                  descriptions={},
                  carried_seeds={}, flags={})
    registers = registers or {}

    def register_number(text):
        """The number of the register 'text' names (RN, or a name of 'registers'), or None."""
        if text.upper().startswith("R") and text[1:].isdigit():
            return int(text[1:])
        return registers.get(text.lower())

    def declare(table, key, overlay_key, name, kind, where):
        """The wider of two names at one place is the field or variable; the narrower one an overlay."""
        old = table.get(key)
        if old is None:
            table[key] = (name, kind)
            return
        if int(old[1][1:]) == int(kind[1:]):
            raise SystemExit(f"{where}: '{name}' has the place and width of '{old[0]}'")
        if int(old[1][1:]) < int(kind[1:]):
            table[key] = (name, kind)
            name, kind = old
        names.overlays[overlay_key + (int(kind[1:]),)] = (name, kind)
    for number, raw in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
        line = raw.split("#", 1)[0].strip()
        parts = line.split()
        if not parts:
            continue
        where = f"{path.name}:{number}"
        if parts[0] == "constant":
            # NAME, or a macro of the runtime's with its arguments (spaces in them kept)
            named = " ".join(parts[3:])
            if len(parts) < 4 or not parts[1].isidentifier() or not re.fullmatch(r"[0-9A-Fa-f]+", parts[2]) \
                    or not re.fullmatch(r"[A-Z][A-Z0-9_]*(\(.*\))?", named) or len(parts) > 4 and "(" not in named:
                raise SystemExit(f"{where}: expected 'constant FUNCTION VALUE NAME' (NAME in capitals, or a "
                                 f"macro NAME(ARGS))")
            value = int(parts[2], 16)
            for (_, other), name in names.constants.items():
                if name == named and other != value:
                    raise SystemExit(f"{where}: {named} is 0x{other:X} already")
            names.constants[(parts[1], value)] = named
            continue
        if parts[0] == "window":
            if len(parts) < 5 or not parts[1].isidentifier() \
                    or not all(re.fullmatch(r"[0-9A-Fa-f]+", part) for part in parts[2:4]) \
                    or not re.fullmatch(r"[A-Z][A-Z0-9_]*", parts[4]):
                raise SystemExit(f"{where}: expected 'window FUNCTION LOW HIGH MACRO ARG...' (MACRO in capitals)")
            low, high = int(parts[2], 16), int(parts[3], 16)
            if not low < high <= 0x10000 or high - low >= 0x10000:
                raise SystemExit(f"{where}: the range {parts[2]}-{parts[3]} is no 16-bit range")
            names.windows[(parts[1], low, high)] = (parts[4], parts[5:])
            continue


        if parts[0] == "task":
            if len(parts) != 2 or not parts[1].isidentifier():
                raise SystemExit(f"{where}: expected 'task FUNCTION'")
            names.tasks.add(parts[1])
            continue
        if parts[0] == "unread":
            if len(parts) != 3 or not parts[1].isidentifier() or register_number(parts[2]) is None:
                raise SystemExit(f"{where}: expected 'unread FUNCTION RN'")
            names.unread.add((parts[1], register_number(parts[2])))
            continue
        if parts[0] == "exit":
            if len(parts) != 3 or not parts[1].isidentifier() or not re.fullmatch(r"[0-9A-Fa-f]+", parts[2]):
                raise SystemExit(f"{where}: expected 'exit FUNCTION ADDRESS'")
            continue    # (decompile.load_program's: exit_lines)
        if parts[0] == "comment":
            words = line.split(None, 2)
            if len(words) != 3 or not words[1].isidentifier():
                raise SystemExit(f"{where}: expected 'comment FUNCTION TEXT'")
            if words[1] in names.comments:
                raise SystemExit(f"{where}: {words[1]} has a comment already")
            names.comments[words[1]] = words[2]
            continue
        if parts[0] == "describe":
            words = raw.strip().split(None, 2)    # (the whole rest of the line: there a '#' is of the text)
            if len(words) != 3 or not re.fullmatch(r"[A-Za-z_]\w*(?:\.\w+)*", words[1]) or "*/" in words[2] or "/*" in words[2]:
                raise SystemExit(f"{where}: expected 'describe PATH TEXT'")
            if words[1] in names.descriptions:
                raise SystemExit(f"{where}: {words[1]} is described already")
            names.descriptions[words[1]] = words[2]
            continue
        if parts[0] == "struct":
            if len(parts) not in (3, 4) or (len(parts) == 4 and parts[3] not in ("rom", "board")):
                raise SystemExit(f"{where}: expected 'struct NAME SIZE [rom|board]'")
            names.structs[parts[1]] = int(parts[2], 16)
            if len(parts) == 4:
                (names.rom_structs if parts[3] == "rom" else names.board_structs).add(parts[1])
            continue
        if parts[0] == "elements":
            region = parts[3] if len(parts) > 3 and parts[3] in ("rom", "ram", "board") else None
            closed = len(parts) > 3 and parts[-1] == "closed"
            pointed = parts[4 if region else 3:len(parts) - closed]
            unaligned = bool(pointed) and pointed[0] == "unaligned"
            if unaligned:
                pointed = pointed[1:]
            if len(parts) < 3 or len(pointed) > 1 or not parts[1].isidentifier() or parts[2] not in VALUE_TYPES \
                    or (unaligned and parts[2] in ("u8", "s8")):
                raise SystemExit(f"{where}: expected 'elements NAME TYPE [rom|ram|board] [unaligned] [STRUCT] [closed]' "
                                 f"with TYPE in {VALUE_TYPES} (wider than a byte when unaligned)")
            if closed and (parts[2] != "u32" or not pointed or region not in (None, "rom")):
                raise SystemExit(f"{where}: only links of the program ROM's are closed")
            if closed:
                names.closed_lists.add(parts[1])
            if parts[1] in names.structs:
                raise SystemExit(f"{where}: '{parts[1]}' is a structure already")
            names.structs[parts[1]] = int(parts[2][1:]) // 8
            if region in (None, "rom"):
                names.rom_structs.add(parts[1])
            elif region == "board":
                names.board_structs.add(parts[1])
            if unaligned:
                names.unaligned.add(parts[1])
            names.arrays[parts[1]] = parts[2]
            names.fields[(parts[1], 0)] = ("element", parts[2])
            if pointed:
                names.targets[(parts[1], 0)] = (pointed[0], int(parts[2][1:]))
            continue
        if parts[0] == "scoped":
            array = re.fullmatch(r"(\w+)\[([0-9A-Fa-f]+)\]", parts[5]) if len(parts) in (6, 7) else None
            if array is not None and array.group(1) in VALUE_TYPES:
                parts[5] = array.group(1)
                names.scoped_arrays[(parts[1], parts[2], int(parts[3], 16))] = int(array.group(2), 16)
            inner = re.fullmatch(r"(\w+)(?:\[([0-9A-Fa-f]+)\])?", parts[5]) if len(parts) == 6 else None
            if inner is not None and inner.group(1) not in VALUE_TYPES and parts[4].isidentifier() \
                    and re.fullmatch(r"[0-9A-Fa-f]+", parts[3]):
                # (structures inside the family's view: their fields are laid out once every line is read)
                names.scoped_members[(parts[1], parts[2], int(parts[3], 16))] = (
                    parts[4], inner.group(1), int(inner.group(2) or "1", 16))
                continue
            if len(parts) not in (6, 7) or parts[5] not in VALUE_TYPES:
                raise SystemExit(f"{where}: expected 'scoped STRUCT FAMILY OFFSET NAME TYPE [STRUCT]' with TYPE in "
                                 f"{VALUE_TYPES}")
            family = names.scoped.setdefault((parts[1], parts[2]), {})
            offset = int(parts[3], 16)
            if offset in family:
                # a second name for the same place: the wider is the field, the narrower its first bytes
                old = family[offset]
                if int(old[1][1:]) == int(parts[5][1:]):
                    raise SystemExit(f"{where}: '{parts[4]}' has the place and width of '{old[0]}'")
                wider, narrower = (old, (parts[4], parts[5])) if int(old[1][1:]) > int(parts[5][1:]) \
                    else ((parts[4], parts[5]), old)
                family[offset] = wider
                names.scoped_overlays.setdefault((parts[1], parts[2]), {})[(offset, int(narrower[1][1:]))] = narrower
            else:
                family[offset] = (parts[4], parts[5])
            if len(parts) == 7:
                names.scoped_targets[(parts[1], parts[2], int(parts[3], 16))] = (parts[6], int(parts[5][1:]))
            continue
        if parts[0] == "alias":
            if len(parts) != 6 or parts[1] != "object" or not re.fullmatch(r"[0-9A-Fa-f]+", parts[3]) \
                    or not parts[4].isidentifier():
                raise SystemExit(f"{where}: expected 'alias object FAMILY OFFSET NAME STRUCT'")
            key = (parts[1], parts[2], int(parts[3], 16))
            if key in names.aliases:
                raise SystemExit(f"{where}: that field is '{names.aliases[key][0]}' too already")
            names.aliases[key] = (parts[4], parts[5])
            continue
        if parts[0] == "top":
            if len(parts) != 4 or not re.fullmatch(r"[0-9A-Fa-f]+", parts[2]) or not parts[3].isidentifier():
                raise SystemExit(f"{where}: expected 'top STRUCT OFFSET NAME'")
            names.tops[(parts[1], int(parts[2], 16))] = parts[3]
            continue
        if parts[0] == "self":
            if len(parts) != 5 or not re.fullmatch(r"[0-9A-Fa-f]+", parts[2]) or not parts[3].isidentifier():
                raise SystemExit(f"{where}: expected 'self STRUCT OFFSET NAME STRUCT'")
            names.selfs[(parts[1], int(parts[2], 16))] = parts[3], parts[4]
            continue
        if parts[0] in ("param", "result"):
            if len(parts) not in (4, 5) or register_number(parts[2]) is None or not parts[3].isidentifier():
                raise SystemExit(f"{where}: expected '{parts[0]} FUNCTION RN NAME [STRUCT]'")
            key = (parts[1], register_number(parts[2]))
            table = names.params if parts[0] == "param" else names.results
            if table.get(key, parts[3]) != parts[3]:
                raise SystemExit(f"{where}: {parts[1]}'s {parts[2]} is '{table[key]}' already")
            table[key] = parts[3]
            if len(parts) == 5:
                names.param_structs[(parts[1], register_number(parts[2]))] = parts[4]
            continue
        if parts[0] == "handback":
            if len(parts) not in (4, 5) or register_number(parts[2]) is None or not parts[3].isidentifier():
                raise SystemExit(f"{where}: expected 'handback FUNCTION RN NAME [STRUCT]'")
            key = (parts[1], register_number(parts[2]))
            if key in names.handbacks:
                raise SystemExit(f"{where}: {parts[1]}'s {parts[2]} is handed back as '{names.handbacks[key][0]}' already")
            names.handbacks[key] = (parts[3], parts[4] if len(parts) == 5 else None)
            continue
        if parts[0] == "local":
            spots = parts[2].split(",") if len(parts) in (5, 6) else []
            value = parts[3] if len(parts) in (5, 6) else ""
            if not re.fullmatch(r"[rtp]\d+|s[0-9A-F]+", value) and register_number(value) is not None:
                value = f"r{register_number(value)}"
            if not spots or any(spot != "entry" and not re.fullmatch(r"[0-9A-Fa-f]{4,6}", spot) for spot in spots) \
                    or not re.fullmatch(r"[rtp]\d+|s[0-9A-F]+", value) or not parts[4].isidentifier():
                raise SystemExit(f"{where}: expected 'local FUNCTION WHERE RN NAME [STRUCT]' or 'local FUNCTION WHERE TN|PN NAME'")
            for spot in spots:
                key = (parts[1], spot if spot == "entry" else int(spot, 16), value)
                names.locals[key] = parts[4]
                if len(parts) == 6:
                    names.local_structs[key] = parts[5]
            continue
        if parts[0] == "flag":
            # (the flag by the processor's name for it, cy z s ov h, or by its C name, carry zero negative...)
            flags = {"z": "zero", "s": "negative", "ov": "overflow", "cy": "carry", "x": "extend", "h": "half_carry"}
            flag = parts[2] if len(parts) == 4 else None
            flag = next((short for short, long in flags.items() if long == flag), flag)
            if len(parts) != 4 or flag not in flags or not parts[3].isidentifier():
                raise SystemExit(f"{where}: expected 'flag FUNCTION FLAG NAME' (FLAG one of "
                                 f"{' '.join(flags)})")
            if names.flags.get((parts[1], flag), parts[3]) != parts[3]:
                raise SystemExit(f"{where}: {parts[1]}'s {parts[2]} is '{names.flags[(parts[1], flag)]}' already")
            names.flags[(parts[1], flag)] = parts[3]
            continue
        if parts[0] == "register":
            # (RN, or the register's name on a processor whose registers have names: d7; with a function, what it
            # hands from one routine it runs to the next)
            if len(parts) not in (3, 4) or register_number(parts[1]) is None or not parts[2].isidentifier()                     or len(parts) == 4 and not parts[3].isidentifier():
                raise SystemExit(f"{where}: expected 'register RN NAME [FUNCTION]'")
            if len(parts) == 4:
                names.carried_seeds[(parts[3], register_number(parts[1]))] = parts[2]
            else:
                names.registers[register_number(parts[1])] = parts[2]
            continue
        if parts[0] == "member":
            inner = re.fullmatch(r"(\w+)(?:\[([0-9A-Fa-f]+)\])?", parts[4]) if len(parts) == 5 else None
            if inner is None or not parts[3].isidentifier() or not re.fullmatch(r"[0-9A-Fa-f]+", parts[2]):
                raise SystemExit(f"{where}: expected 'member STRUCT OFFSET NAME INNER[COUNT]'")
            names.members[(parts[1], int(parts[2], 16))] = (parts[3], inner.group(1),
                                                            int(inner.group(2), 16) if inner.group(2) else 1)
            continue
        if parts[0] == "variant":
            which = re.fullmatch(r"after=([A-Za-z_]\w*)|(\w+)=(-?\d+)(?::(-?\d+))?", parts[4]) \
                if len(parts) in (5, 6) else None
            if which is None or not parts[2].isidentifier() or not re.fullmatch(r"[0-9A-Fa-f]+", parts[3]) \
                    or parts[5:] not in ([], ["end"]):
                raise SystemExit(f"{where}: expected 'variant STRUCT CASE SIZE MEMBER=N|MEMBER=LOW:HIGH|after=CASE "
                                 "[end]'")
            cases = names.variants.setdefault(parts[1], {})
            if parts[2] in cases:
                raise SystemExit(f"{where}: {parts[1]} has a case {parts[2]} already")
            after, member, low, high = which.groups()
            cases[parts[2]] = Variant(int(parts[3], 16), member, int(low or 0), int(high or low or 0), after,
                                      parts[5:] == ["end"])
            continue
        if parts[0] == "field" and len(parts) in (5, 6) and "." in parts[1]:
            # (a member of a case of a record of several sizes: STRUCT.CASE)
            array = re.fullmatch(r"(\w+)\[([0-9A-Fa-f]+)\]", parts[4])
            kind = array.group(1) if array is not None else parts[4]
            struct, _, case = parts[1].partition(".")
            if kind not in VALUE_TYPES or not parts[3].isidentifier() or not re.fullmatch(r"[0-9A-Fa-f]+", parts[2]):
                raise SystemExit(f"{where}: expected 'field STRUCT.CASE OFFSET NAME TYPE [STRUCT]' with TYPE in "
                                 f"{VALUE_TYPES}")
            names.variant_fields.setdefault((struct, case), {})[int(parts[2], 16)] = (
                parts[3], kind, int(array.group(2), 16) if array is not None else None,
                parts[5] if len(parts) == 6 else None)
            continue
        if parts[0] == "field":
            array = re.fullmatch(r"(\w+)\[([0-9A-Fa-f]*)\]", parts[4]) if len(parts) in (5, 6) else None
            if array is not None and array.group(1) not in VALUE_TYPES and not array.group(2) and len(parts) == 5:
                # (records of another structure that follow the record, as many as it says)
                names.record_arrays[(parts[1], int(parts[2], 16))] = array.group(1)
                names.record_array_names[(parts[1], int(parts[2], 16))] = parts[3]
                continue
            if array is not None and array.group(1) in VALUE_TYPES:
                parts[4] = array.group(1)
                names.field_arrays[(parts[1], int(parts[2], 16))] = int(array.group(2), 16) if array.group(2) else None
            if len(parts) not in (5, 6) or parts[4] not in VALUE_TYPES:
                raise SystemExit(f"{where}: expected 'field STRUCT OFFSET NAME TYPE [STRUCT]' with TYPE in {VALUE_TYPES}")
            declare(names.fields, (parts[1], int(parts[2], 16)), (parts[1], int(parts[2], 16)), parts[3], parts[4],
                    where)
            if len(parts) == 6:
                if parts[5].endswith("[]"):
                    # (an array of its records: up to what comes next, as its assets lay it out)
                    parts[5] = parts[5][:-2]
                    names.target_arrays.add((parts[1], int(parts[2], 16)))
                names.targets[(parts[1], int(parts[2], 16))] = (parts[5], int(parts[4][1:]))
            continue
        if len(parts) >= 2 and parts[1] == "anchor":
            if len(parts) != 4 or not parts[2].isidentifier() or not re.fullmatch(r"[0-9A-Fa-f]+", parts[3]):
                raise SystemExit(f"{where}: expected 'ADDRESS anchor VARIABLE OFFSET'")
            names.anchors[int(parts[0], 16)] = (parts[2], int(parts[3], 16))
            continue
        if len(parts) >= 2 and parts[1] == "port":
            if len(parts) != 3 or not parts[2].isidentifier():
                raise SystemExit(f"{where}: expected 'ADDRESS port NAME'")
            names.ports[int(parts[0], 16)] = parts[2]
            continue
        if len(parts) < 2 or parts[1] not in ("var", "io", "table"):
            continue
        if parts[1] == "table" and len(parts) == 4 and parts[3] not in VALUE_TYPES:
            # a table of records: checked against the structures once they are all read (NAME[COUNT]: how many, which
            # a table of links whose array of pointers is made from it needs, z80/links.py)
            name, _, count = parts[2].partition("[")
            if count:
                if not count.endswith("]") or not count[:-1].isdigit() or not name.isidentifier():
                    raise SystemExit(f"{where}: expected 'ADDRESS table NAME[COUNT] STRUCT'")
                names.counts[int(parts[0], 16)] = int(count[:-1])
            names.record_tables[int(parts[0], 16)] = (name, parts[3])
            continue
        if len(parts) not in (4, 5) or parts[3] not in VALUE_TYPES or (len(parts) == 5 and parts[1] == "io"):
            raise SystemExit(f"{where}: expected 'ADDRESS {parts[1]} NAME TYPE' with TYPE in {VALUE_TYPES}")
        address = int(parts[0], 16)
        target = {"var": names.variables, "io": names.hardware, "table": names.tables}[parts[1]]
        if parts[1] in ("var", "table") and "[" in parts[2]:
            # an array: NAME[COUNT], its elements one after another (a table's count lets the C read it from an
            # element past its first: steer_frames_by_steering by the steering, from its middle; or one of them by its
            # own address: krang_animations[3])
            name, _, count = parts[2].partition("[")
            if not count.endswith("]") or not count[:-1].isdigit() or not name.isidentifier():
                raise SystemExit(f"{where}: expected 'ADDRESS {parts[1]} NAME[COUNT] TYPE'")
            parts[2] = name
            names.counts[address] = int(count[:-1])
        if parts[1] == "var":
            declare(target, address, ("global", address), parts[2], parts[3], where)
        else:
            target[address] = (parts[2], parts[3])
        if len(parts) == 5:
            if parts[4].endswith("[]"):
                parts[4] = parts[4][:-2]
                names.target_arrays.add(("global", address))
            names.targets[("global", address)] = (parts[4], int(parts[3][1:]))
    for struct, cases in names.variants.items():
        if struct not in names.rom_structs:
            raise SystemExit(f"{path.name}: {struct} has cases (variant lines) and is no record of the program ROM's")
        for case, variant in cases.items():
            if variant.after is not None and (variant.after not in cases or cases[variant.after].after is not None
                                              or cases[variant.after].end):
                raise SystemExit(f"{path.name}: {struct}'s {case} follows {variant.after}, which is no case that "
                                 "something follows")
    for (struct, family, offset), (name, pointed) in names.aliases.items():
        if names.scoped.get((struct, family), {}).get(offset, ("", ""))[1] != "u32" or pointed not in names.rom_structs:
            raise SystemExit(f"{path.name}: the alias {name} of {struct} {family} at {offset:X} is no name for a 32-bit "
                             "field of that family, or points at no record of the program ROM's")
        if any(name == other for other, _kind in names.scoped[(struct, family)].values()):
            raise SystemExit(f"{path.name}: {struct} {family} has a field {name} already")
    for (struct, offset), name in names.tops.items():
        if struct not in names.rom_structs or names.fields.get((struct, offset), ("", ""))[1] != "u32" \
                or names.targets.get((struct, offset), ("", 0))[0] not in names.rom_structs:
            raise SystemExit(f"{path.name}: {name} is on top of no link of {struct}, a record of the program ROM's")
        if any(name == other for (owner, _offset), (other, _kind) in names.fields.items() if owner == struct):
            raise SystemExit(f"{path.name}: {struct} has a field {name} already")
    for (struct, offset), (name, kind) in names.selfs.items():
        if struct not in names.rom_structs or kind not in names.rom_structs \
                or names.fields.get((struct, offset), ("", ""))[1] != "u16" or (struct, offset) in names.field_arrays \
                or any(name == other for (owner, _offset), (other, _kind) in names.fields.items() if owner == struct):
            raise SystemExit(f"{path.name}: {name} is no new name for what a halfword of {struct}, a record of the "
                             f"program ROM's, leads to, or {kind} is none of its kinds")
    for struct in names.closed_lists:
        if names.targets[(struct, 0)][0] not in names.rom_structs:
            raise SystemExit(f"{path.name}: the closed links of {struct} lead to no record of the program ROM's")
    for struct, case in names.variant_fields:
        if case not in names.variants.get(struct, {}):
            raise SystemExit(f"{path.name}: {struct}.{case} has fields and no variant line")

    def structure(pointed):
        """True for STRUCT or STRUCT.FAMILY, STRUCT+OFFSET or STRUCT@BASE (a byte offset from BASE to one), and for
        STRUCT.CASE, STRUCT.CASE.CASE... of a record of several sizes."""
        pointed = pointed.partition("@")[0].partition("+")[0]
        struct, dot, family = pointed.partition(".")
        if dot and struct in names.variants:
            return all(case in names.variants[struct] for case in family.split("."))
        return struct in names.structs and (not dot or family.isidentifier())
    for (struct, offset), (name, inner, count) in names.members.items():
        if struct not in names.structs or inner not in names.structs \
                or offset + names.structs[inner] * count > names.structs[struct]:
            raise SystemExit(f"{path.name}: the member {name} of {struct} at {offset:X} is no structure, or runs "
                             "past its end")
    for (struct, family, offset), (name, inner, count) in sorted(names.scoped_members.items()):
        # (a structure of the state's with fields of values only, each a field of the family's: NAME[i].FIELD)
        size = names.structs.get(inner)
        if not size or inner in names.rom_structs or inner in names.board_structs or inner in names.arrays \
                or any(key[0] == inner for key in names.members) or not count:
            raise SystemExit(f"{path.name}: the member {name} of {struct}'s {family} is no structure of the state's "
                             "with fields of values only")
        own = names.scoped.setdefault((struct, family), {})
        inside = sorted((field_offset, found) for (field_struct, field_offset), found in names.fields.items()
                        if field_struct == inner)
        for number in range(count):
            for field_offset, (field_name, kind) in inside:
                place = offset + number * size + field_offset
                if place in own:
                    raise SystemExit(f"{path.name}: {struct}'s {family} names {place:X} '{own[place][0]}', inside its "
                                     f"member {name}")
                own[place] = (f"{name}[{number}].{field_name}" if count > 1 else f"{name}.{field_name}", kind)
                if names.field_arrays.get((inner, field_offset)) is not None:
                    names.scoped_arrays[(struct, family, place)] = names.field_arrays[(inner, field_offset)]
    for (struct, offset), count in names.field_arrays.items():
        if count is None and (struct not in names.rom_structs or offset != names.structs.get(struct)):
            raise SystemExit(f"{path.name}: {struct}'s array at {offset:X} goes on past the record: it has to be a "
                             "record of the program ROM's, and start at its end")
    for (struct, offset), records in names.record_arrays.items():
        if struct not in names.rom_structs or records not in names.rom_structs or offset != names.structs.get(struct):
            raise SystemExit(f"{path.name}: the records {records}[] of {struct} at {offset:X} have to follow a record of "
                             "the program ROM's at its end, and be records of the program ROM's")
    for address, (name, record) in names.record_tables.items():
        if record not in names.rom_structs:
            raise SystemExit(f"{path.name}: the table {name} holds '{record}', which is no record of the program ROM "
                             "(struct NAME SIZE rom, or elements)")
    # (what is a memory and no structure: the program ROM, a device, the profile's memories of the board)
    regions = {"rom", "io"} | set(getattr(game_profile, "BOARD_PLACES", {}))
    for (pointed, _) in list(names.targets.values()) + list(names.scoped_targets.values()):
        # (a target 'code': the field, or the elements, hold the address of code, a function member of a record kind
        # the loader makes native, or a list of functions: the C keeps the functions' numbers there)
        if not structure(pointed) and pointed not in regions | {"code"}:
            raise SystemExit(f"{path.name}: points at '{pointed}', which is no struct (nor 'rom', 'io' or 'code')")
    for (function, register), (_name, pointed) in names.handbacks.items():
        if pointed is not None and pointed not in names.structs:
            place = next((name.upper() for name, number in registers.items() if number == register), f"R{register}")
            raise SystemExit(f"{path.name}: {function}'s {place} is handed back as a pointer to '{pointed}', which is "
                             "no struct")
    for (function, _), pointed in names.param_structs.items():
        if not structure(pointed) and pointed not in regions:
            raise SystemExit(f"{path.name}: a parameter of {function} points at '{pointed}', which is no struct "
                             "(nor 'rom' or 'io')")
    variable_names = {name for name, _ in names.variables.values()}
    for (function, _, _), pointed in names.local_structs.items():
        if pointed.startswith("&") and pointed[1:] in variable_names:
            continue    # (a pointer to a variable: &NAME, the test mode's R20 at its settings)
        # (none: an address the code works on whatever is there, that points at no structure the C names, though one
        # starts there: TMNT's clear_objects zeroes the objects from their end down, where the players' slots begin)
        if not structure(pointed) and pointed not in regions | {"none"}:
            raise SystemExit(f"{path.name}: a local of {function} points at '{pointed}', which is no struct "
                             "(nor 'rom' or 'io')")
    return names


def load_trace(paths, fold_mirrors=True):
    """Read s32ref address lists: (program addresses, count of addresses outside the program ROM).

    With fold_mirrors the addresses are folded to their canonical copy; without it they are kept as
    executed, which is what the C generator needs.
    """
    addresses = set()
    outside = 0
    for path in paths:
        for line in Path(path).read_text(encoding="ascii").splitlines():
            if not line or line.startswith("#"):
                continue
            address = int(line, 16)
            canonical = game_profile.rom.canonical_address(address)
            if canonical is None:
                outside += 1
            else:
                addresses.add(canonical if fold_mirrors else address & 0xFFFFFF)
    return addresses, outside


class Analysis:
    """Static analysis of the V70 program.

    With fold_mirrors (the listing) every address is folded to its canonical copy. Without it
    (the C generator) addresses are kept as the CPU runs them: the same ROM bytes reached through
    two mirrors are two separate pieces of code, because PC-relative operands differ.
    'entries' replaces the code entry points of symbols.txt: a list of (address, kind).
    """

    def __init__(self, image, symbols, trace=frozenset(), fold_mirrors=True, entries=None):
        self.image = image
        self.mem = game_profile.rom.ProgramMemory(image)
        self.symbols = symbols
        self.fold = fold_mirrors
        self.entries = entries
        self.executed = trace    # addresses a real run executed
        self.trace_added = 0     # executed addresses the static analysis had not reached
        self.trace_conflicts = []  # executed addresses inside a statically decoded instruction
        self.trace_outside = 0   # executed addresses outside the program ROM (code in RAM)
        self.instructions = {}   # start address -> Instruction
        self.owner = {}          # every byte of decoded code -> start of its instruction
        self.labels = {}         # address -> "func" | "loc" | "data"
        self.invalid = []        # (address, text, where the path came from)
        self.unresolved = []     # (address, text): jumps and calls whose target needs run-time data
        self.overlaps = []       # (address, start of the instruction already covering it, origin)
        self.outside = []        # (address, target): targets outside the program ROM
        self.slots = set()       # displacements of memory slots that indirect calls read their target from
        self.pointer_writes = [] # (address of the store, stored value, slot displacement)
        self.table_writes = []   # (address of the store, table address, slot displacement): an entry of a
                                 # table of code addresses stored into a slot
        self.table_loads = {}    # while tracing: register -> the table "mov.w table[PC](Rx), reg" loaded it from
        self.rejected = []       # (candidate, address of the store): stored values that do not decode cleanly
        self.data_words = {}     # address of a pointer table entry -> address it points to
        self.described = []      # (first, stop): bytes of the tables symbols.txt describes with a layout
        self.described_targets = set()  # code addresses those tables hold
        self.data_fields = {}    # address of a described table's data field (data=) -> the address it holds
        self.table_targets = {}  # name of such a table -> the code addresses it holds
        self.jump_tables = {}    # address of "jmp table(Rx)" -> addresses of its "br" entries
        self.call_tables = {}    # address of "jsr table(Rx)" -> addresses of its "br" entries
        self.pointer_tables = {} # address of "jsr [Rx]" fed by a table -> addresses in the table
        self.return_jumps = {}   # address of a return that lands on a pushed address -> that address
        self.push_jumps = {}     # address of a jump that acts as a call (pushed return) -> return address
        self.pending = deque()

    def key(self, address):
        """The address code is known by: canonical, or as executed (24-bit) without folding."""
        canonical = game_profile.rom.canonical_address(address)
        if canonical is None:
            return None
        return canonical if self.fold else address & 0xFFFFFF

    @staticmethod
    def fits(address, length):
        """True if an instruction at 'address' lies inside one ROM area (does not run off its end)."""
        start = game_profile.rom.canonical_address(address)
        end = game_profile.rom.canonical_address(address + length - 1)
        return start is not None and end == start + length - 1

    def add_target(self, address, kind, origin, label=True):
        key = self.key(address)
        if key is None:
            self.outside.append((origin, address))
            return
        if label and (kind == "func" or key not in self.labels):
            self.labels[key] = kind
        self.pending.append((key, origin))

    def run(self):
        if self.entries is None:
            for address, symbol in sorted(self.symbols.items()):
                if symbol.kind == "data":
                    self.labels[address] = "data"
                else:
                    self.add_target(address, "func" if symbol.kind == "func" else "loc", address)
        else:
            for address, kind in self.entries:
                self.add_target(address, kind, address)
        for address, symbol in sorted(self.symbols.items()):
            if symbol.layout is not None:
                self.described_table(address, symbol)
        # a computed call symbols.txt says goes to a described table's code (calls=): its targets
        for address, symbol in sorted(self.symbols.items()):
            if symbol.calls is not None:
                if symbol.calls not in self.table_targets:
                    raise SystemExit(f"symbols.txt: {symbol.name} calls {symbol.calls}, which is no described table")
                self.pointer_tables[address] = sorted(self.table_targets[symbol.calls])
        tried = set()
        self.settle(tried)
        if not self.executed:
            return

        # executed addresses the static analysis did not reach become entry points
        added = [address for address in sorted(self.executed)
                 if address not in self.instructions and address not in self.owner]
        for address in added:
            self.add_target(address, "loc", address, label=False)
        self.settle(tried)
        self.trace_added = sum(1 for address in added if address in self.instructions)
        # label the ones that are not just the next instruction of other executed code
        fall_through = {instruction.address + instruction.length for instruction in self.instructions.values()
                        if instruction.flow not in (dis.FLOW_JUMP, dis.FLOW_RETURN)}
        for address in added:
            if address in self.instructions and address not in fall_through:
                self.labels.setdefault(address, "loc")
        self.trace_conflicts = sorted((address, self.owner[address]) for address in self.executed
                                      if address not in self.instructions and address in self.owner)

    def described_table(self, address, symbol):
        """Follow the code addresses of a table that symbols.txt describes, and keep the bytes it spans."""
        layout = symbol.layout
        if layout.lists is not None:
            arrays = [address + self.mem.r16(address + 2 * number) for number in range(layout.lists)]
            self.described.append((address, address + 2 * layout.lists))
        elif layout.pointers is not None:
            # (an address of 0 is no array)
            arrays = [game_profile.rom.canonical_address(self.mem.r32(address + 4 * number))
                      for number in range(layout.pointers) if self.mem.r32(address + 4 * number)]
            self.described.append((address, address + 4 * layout.pointers))
            if None in arrays:
                raise SystemExit(f"symbols.txt: {symbol.name} points outside the program ROM")
        else:
            arrays = [address]
        arrays = list(arrays)
        seen_arrays = set(arrays)
        while arrays:
            array = arrays.pop(0)
            record = array
            count = layout.count
            if layout.prefixed:
                count = self.mem.r32(array) if layout.prefix_bytes == 4 else self.mem.r16(array)
                if layout.prefix_in_bytes:
                    count //= layout.record
                record += layout.prefix_bytes
            for number in range(MAX_RECORDS):
                if count is not None and number == count:
                    break
                length = layout.record
                if layout.kinds is not None:
                    kind_offset, lengths = layout.kinds
                    kind = self.mem.r16(record + kind_offset)
                    if kind not in lengths:
                        raise SystemExit(f"symbols.txt: {symbol.name} record at {record:06X} is of kind "
                                         f"{kind:X}, which its layout does not list")
                    length = lengths[kind]
                    if length == 0:
                        record += kind_offset + 2
                        break
                    if length == FORK:
                        table = record + kind_offset + 2
                        first = game_profile.rom.canonical_address(self.mem.r32(table))
                        branches = (first - table) // 4 if first is not None and first > table else 0
                        if not 1 <= branches <= 8:
                            raise SystemExit(f"symbols.txt: {symbol.name} fork at {record:06X} has no table of "
                                             f"arrays after it")
                        for number in range(branches):
                            branch = game_profile.rom.canonical_address(self.mem.r32(table + 4 * number))
                            if branch not in seen_arrays:
                                seen_arrays.add(branch)
                                arrays.append(branch)
                        record = table + 4 * branches
                        break
                if layout.end is not None \
                        and (self.mem.r32(record) if layout.end_bytes == 4 else self.mem.r16(record)) == layout.end:
                    record += layout.end_bytes
                    break
                for offset, base in layout.code:
                    if offset + (4 if base is None else 2) > length:
                        continue   # a shorter kind of record has no such field
                    value = self.mem.r32(record + offset) if base is None else base + self.mem.r16(record + offset)
                    if value == 0:
                        continue   # no handler
                    target = game_profile.rom.canonical_address(value)
                    if target is None or not any(start <= target < end for start, end in CODE_CHIPS):
                        raise SystemExit(f"symbols.txt: {symbol.name} record at {record:06X} holds "
                                         f"{value:08X} at +{offset}, which is not in the code ROM")
                    if base is None:
                        self.data_words[record + offset] = target
                    self.add_target(value, "func", record + offset)
                    self.described_targets.add(value & 0xFFFFFF)
                    self.table_targets.setdefault(symbol.name, set()).add(value & 0xFFFFFF)
                for offset in layout.data:
                    if offset + 4 > length:
                        continue   # a shorter kind of record has no such field
                    # (the V70 sees 24 address bits: a byte above them may hold something else)
                    target = game_profile.rom.canonical_address(self.mem.r32(record + offset) & 0xFFFFFF)
                    if target is not None and self.mem.r32(record + offset) & 0xFFFFFF:
                        self.data_fields[record + offset] = target
                record += length
            else:
                raise SystemExit(f"symbols.txt: {symbol.name} array at {array:06X} has no end in sight")
            self.described.append((array, record))

    def settle(self, tried):
        """Follow every pending path, then stored code pointers, until nothing new turns up."""
        while True:
            while self.pending:
                address, origin = self.pending.popleft()
                self.trace(address, origin)
            # stored code pointers whose slot is read by an indirect call
            found = False
            for store, table, slot in self.table_writes:
                if slot not in self.slots or (table, store) in tried:
                    continue
                tried.add((table, store))
                self.pointer_table(table, True, store)
                found = found or bool(self.pending)
            for store, value, slot in self.pointer_writes:
                candidate = self.key(value)
                if slot not in self.slots or candidate is None or (candidate, store) in tried:
                    continue
                tried.add((candidate, store))
                if candidate in self.instructions:
                    # already decoded through a branch, but the indirect call enters there too
                    self.labels[candidate] = "func"
                elif self.trial(candidate):
                    self.add_target(candidate, "func", store)
                    found = True
                else:
                    self.rejected.append((candidate, store))
            if not found:
                return

    def trial(self, start, limit=4000):
        """Decode one function's local flow without committing it: clean if no invalid or overlapping code."""
        seen = set()
        stack = [start]
        while stack and len(seen) < limit:
            address = stack.pop()
            while address not in seen and address not in self.instructions:
                if address in self.owner:
                    return False
                instruction = dis.decode(self.mem, address)
                if instruction.flow == dis.FLOW_INVALID or not self.fits(address, instruction.length):
                    return False
                seen.add(address)
                if instruction.target is not None:
                    target = self.key(instruction.target)
                    if target is None:
                        return False
                    if instruction.flow in (dis.FLOW_BRANCH, dis.FLOW_JUMP):
                        stack.append(target)
                if instruction.flow in (dis.FLOW_JUMP, dis.FLOW_RETURN):
                    break
                address += instruction.length
        return True

    def branch_table(self, base, called, origin):
        """A run of 'br' or fixed 'jmp' entries (and 'nop' padding) indexed by a register."""
        cursor = self.key(base)
        if cursor is None:
            self.outside.append((origin, base))
            return
        self.labels.setdefault(cursor, "loc")
        entries = (self.call_tables if called else self.jump_tables).setdefault(origin, [])
        first = cursor
        for _ in range(1024):
            entry = dis.decode(self.mem, cursor)
            # the first entry may branch on a flag the code before the jump always leaves the same way
            # (0996A7: "be", Z set by the test that ended the run): it falls through to the second
            conditional = cursor == first and entry.flow == dis.FLOW_BRANCH and entry.mnemonic.startswith("b") \
                and entry.target is not None
            if entry.mnemonic == "br" or (entry.mnemonic == "jmp" and entry.target is not None) or conditional:
                self.add_target(cursor, "loc", origin, label=False)
                entries.append(cursor)
                if called:
                    target = self.key(entry.target)
                    if target is not None:
                        self.labels[target] = "func"
            elif entry.mnemonic == "nop":
                self.add_target(cursor, "loc", origin, label=False)
                entries.append(cursor)
            else:
                # the last case can be plain code right after the branches (seen at 0998B8), even code one of
                # the branches leads to as well: the game uses that index (00353C's, at 003548)
                if cursor in self.instructions or self.trial(cursor):
                    self.add_target(cursor, "func" if called else "loc", origin, label=False)
                    entries.append(cursor)
                return
            cursor += entry.length

    def pointer_table(self, base, called, origin):
        """A run of 32-bit code addresses indexed by a register; ends at the first entry that is not code."""
        cursor = self.key(base)
        if cursor is None:
            self.outside.append((origin, base))
            return
        self.labels.setdefault(cursor, "data")
        targets = self.pointer_tables.setdefault(origin, [])
        first_after = None      # the nearest target after the table: a table never runs into its own code
        for _ in range(512):
            if first_after is not None and cursor >= first_after:
                return
            word = self.mem.r32(cursor)
            if word >> 24:
                return          # an address on the 24-bit bus has nothing in its top byte
            target = self.key(word)
            if target is None or not self.trial(target):
                return
            if target > cursor and (first_after is None or target < first_after):
                first_after = target
            self.data_words[cursor] = target
            targets.append(target)
            self.add_target(target, "func" if called else "loc", origin)
            cursor += 4

    def trace(self, address, origin):
        previous = None
        self.table_loads = {}
        while True:
            if address in self.instructions:
                return
            if address in self.owner:
                self.overlaps.append((address, self.owner[address], origin))
                return
            instruction = dis.decode(self.mem, address)
            last_byte = address + instruction.length - 1
            if instruction.flow == dis.FLOW_INVALID or not self.fits(address, instruction.length):
                self.invalid.append((address, instruction.text, origin))
                return
            taken = [a for a in range(address, last_byte + 1) if a in self.owner]
            if taken:
                self.overlaps.append((address, self.owner[taken[0]], origin))
                return

            self.instructions[address] = instruction
            for byte_address in range(address, last_byte + 1):
                self.owner[byte_address] = address
            self.follow(instruction, previous)
            self.note_table_load(instruction)
            if instruction.flow in (dis.FLOW_JUMP, dis.FLOW_RETURN):
                return
            previous = instruction
            address += instruction.length

    def follow(self, instruction, previous):
        kind = "func" if instruction.flow == dis.FLOW_CALL else "loc"
        first = instruction.operands[0] if instruction.operands else None
        pushed = self.pushed_return(previous)
        if instruction.flow == dis.FLOW_JUMP and instruction.target is not None and pushed is not None:
            # "movea back[PC], [-SP]" + "br func": a call to func that returns to 'back'
            self.add_target(pushed, "loc", previous.address)
            self.add_target(instruction.target, "func", instruction.address)
            self.push_jumps[instruction.address] = self.key(pushed)
        elif instruction.target is not None:
            self.add_target(instruction.target, kind, instruction.address)
        elif instruction.target_pointer is not None:
            pointer = self.key(instruction.target_pointer)
            if pointer is None:
                self.unresolved.append((instruction.address, instruction.text))
            else:
                self.labels.setdefault(pointer, "data")
                self.add_target(self.mem.r32(pointer), kind, instruction.address)
        elif instruction.mnemonic in ("jmp", "jsr") and first.mode in ("pc_disp_indexed", "direct_indexed"):
            # a jump through a table right after pushing a return address calls the entries (seen at 099881)
            called = instruction.mnemonic == "jsr" or pushed is not None
            self.branch_table(first.value, called, instruction.address)
        elif instruction.mnemonic in ("jmp", "jsr") and first.mode == "reg_indirect" \
                and (self.loads_table_entry(previous, first.reg) or first.reg in self.table_loads):
            table = previous.operands[0].value if self.loads_table_entry(previous, first.reg) \
                else self.table_loads[first.reg]
            self.pointer_table(table, instruction.mnemonic == "jsr", instruction.address)
        elif instruction.mnemonic in ("jmp", "jsr", "call"):
            self.unresolved.append((instruction.address, instruction.text))
            if first is not None and first.mode == "disp_indirect":
                self.slots.add(first.disp)

        # code pointer stores: "movea.b func[PC], slot", "movea.b func, slot" or "mov.w #func, slot"
        if len(instruction.operands) == 2 and instruction.flow == dis.FLOW_NORMAL:
            source, dest = instruction.operands
            if dest.mode == "disp":
                if instruction.mnemonic.startswith("movea") and source.mode in ("pc_disp", "direct"):
                    self.pointer_writes.append((instruction.address, source.value, dest.disp))
                elif instruction.mnemonic == "mov.w" and source.mode == "immediate" and not source.value >> 24:
                    # (a word with its top byte set is data, not a code address: "mov.w #F800F800, 4[R27]")
                    self.pointer_writes.append((instruction.address, source.value, dest.disp))
                elif instruction.mnemonic == "mov.w" and source.mode == "pc_disp_indexed":
                    self.table_writes.append((instruction.address, source.value, dest.disp))

        # "movea target[PC], [-SP]" right before a return: the return lands on target
        if instruction.flow == dis.FLOW_RETURN and pushed is not None:
            self.add_target(pushed, "loc", previous.address)
            self.return_jumps[instruction.address] = self.key(pushed)

        # any "movea target[PC], [-SP]" pushes a place a later return may land on (a loop head, say);
        # it could also be a data pointer passed on the stack, so it has to decode cleanly first
        own = self.pushed_return(instruction)
        if own is not None:
            candidate = self.key(own)
            if candidate is not None and (candidate in self.instructions or self.trial(candidate)):
                self.add_target(own, "loc", instruction.address)

    def note_table_load(self, instruction):
        """Keeps which registers hold an entry of a PC-relative table: set by "mov.w table[PC](Rx), reg",
        forgotten when the register is written again or a call may change it"""
        if instruction.flow == dis.FLOW_CALL:
            self.table_loads.clear()
            return
        if not instruction.operands:
            return
        dest = instruction.operands[-1]
        if dest.mode != "reg":
            return
        if self.loads_table_entry(instruction, dest.reg):
            self.table_loads[dest.reg] = instruction.operands[0].value
        else:
            self.table_loads.pop(dest.reg, None)

    @staticmethod
    def pushed_return(previous):
        """The address a "movea target[PC], [-SP]" pushes, or None for any other instruction."""
        if previous is None or not previous.mnemonic.startswith("movea") or len(previous.operands) != 2:
            return None
        source, dest = previous.operands
        if source.mode == "pc_disp" and dest.mode == "autodec" and dest.reg == STACK_POINTER:
            return source.value
        return None

    @staticmethod
    def loads_table_entry(previous, reg):
        """True for "mov.w table[PC](Rx), reg": a 32-bit read from a PC-relative table into reg."""
        if previous is None or previous.mnemonic != "mov.w" or len(previous.operands) != 2:
            return False
        source, dest = previous.operands
        return source.mode == "pc_disp_indexed" and dest.mode == "reg" and dest.reg == reg

    def label_name(self, address):
        if address in self.symbols:
            return self.symbols[address].name
        kind = self.labels.get(address)
        if kind is None:
            return None
        prefix = {"func": "func", "loc": "loc", "data": "data"}[kind]
        return f"{prefix}_{address:06X}"

    def target_comment(self, instruction):
        target = instruction.target
        if target is None and instruction.target_pointer is not None:
            target = instruction.target_pointer
        if target is None:
            return ""
        canonical = game_profile.rom.canonical_address(target)
        name = self.label_name(canonical) if canonical is not None else None
        return f"  ; {name}" if name else ""


def write_listing(analysis, path):
    image = analysis.image
    with open(path, "w", encoding="ascii", newline="\n") as out:
        out.write("; OutRunners (orunners, World) - V70 program\n")
        out.write("; Generated by tools/disassemble.py from the user's own ROM. Do not redistribute.\n")
        for start, end in game_profile.rom.PROGRAM_AREAS:
            out.write(f"\n; ======== {start:06X}-{end - 1:06X} ========\n")
            address = start
            while address < end:
                label = analysis.label_name(address)
                if label:
                    out.write(f"\n{label}:\n")
                instruction = analysis.instructions.get(address)
                if instruction:
                    raw = image[address:address + min(instruction.length, 10)].hex(" ")
                    if instruction.length > 10:
                        raw += " .."
                    comment = analysis.target_comment(instruction)
                    out.write(f"    {address:06X}  {raw:<32} {instruction.text}{comment}\n")
                    address += instruction.length
                    continue
                if address in analysis.data_words:
                    value = int.from_bytes(image[address:address + 4], "little")
                    name = analysis.label_name(analysis.data_words[address])
                    out.write(f"    {address:06X}  .long {value:08X}{'':<38} ; {name}\n")
                    address += 4
                    continue
                stop = address + 1
                while stop < end and stop - address < 16 and stop not in analysis.instructions \
                        and stop not in analysis.data_words and analysis.label_name(stop) is None:
                    stop += 1
                chunk = image[address:stop]
                text = "".join(chr(b) if 0x20 <= b < 0x7F else "." for b in chunk)
                values = ",".join(f"{b:02X}" for b in chunk)
                out.write(f"    {address:06X}  .byte {values:<47} ; {text}\n")
                address = stop


def write_report(analysis, path):
    lines = ["V70 program analysis", "====================", ""]
    total_code = 0
    total_size = 0
    for start, end in game_profile.rom.PROGRAM_AREAS:
        code = sum(1 for a in range(start, end) if a in analysis.owner)
        total_code += code
        total_size += end - start
        lines.append(f"{start:06X}-{end - 1:06X}: {code:7} of {end - start:7} bytes decoded as code "
                     f"({100 * code / (end - start):5.1f}%)")
    lines.append(f"total:         {total_code:7} of {total_size:7} bytes ({100 * total_code / total_size:5.1f}%)")
    functions = sum(1 for kind in analysis.labels.values() if kind == "func")
    lines += [
        "",
        f"instructions:        {len(analysis.instructions)}",
        f"functions:           {functions}",
        f"code labels:         {sum(1 for kind in analysis.labels.values() if kind == 'loc')}",
        f"unresolved jumps:    {len(analysis.unresolved)}",
        f"invalid paths:       {len(analysis.invalid)}",
        f"overlapping paths:   {len(analysis.overlaps)}",
        f"targets outside ROM: {len(analysis.outside)}",
    ]
    if analysis.executed:
        confirmed = sum(1 for address in analysis.executed if address in analysis.instructions)
        lines += [
            "",
            f"trace: executed addresses        {len(analysis.executed)}",
            f"trace: found by static analysis  {confirmed - analysis.trace_added}",
            f"trace: added from the trace      {analysis.trace_added}",
            f"trace: conflicts                 {len(analysis.trace_conflicts)}",
            f"trace: outside the program ROM   {analysis.trace_outside}",
        ]
    sections = [
        ("Unresolved jumps and calls (target comes from registers or RAM)", analysis.unresolved,
         lambda item: f"{item[0]:06X}  {item[1]}"),
        ("Invalid instructions reached", analysis.invalid,
         lambda item: f"{item[0]:06X}  {item[1]:<30} reached from {item[2]:06X}"),
        ("Overlapping instructions", analysis.overlaps,
         lambda item: f"{item[0]:06X}  inside instruction at {item[1]:06X}, reached from {item[2]:06X}"),
        ("Targets outside the program ROM", analysis.outside,
         lambda item: f"{item[0]:06X}  -> {item[1]:08X}"),
        ("Stored code pointers rejected by the trial decode", analysis.rejected,
         lambda item: f"{item[0]:06X}  stored at {item[1]:06X}"),
        ("Executed addresses inside a statically decoded instruction", analysis.trace_conflicts,
         lambda item: f"{item[0]:06X}  inside instruction at {item[1]:06X}"),
    ]
    for title, items, render in sections:
        if items:
            lines += ["", title, "-" * len(title)]
            lines += [render(item) for item in sorted(items)]
    path.write_text("\n".join(lines) + "\n", encoding="ascii")
    return lines


def main():
    arguments = sys.argv[1:]
    trace_paths = []
    while "--trace" in arguments:
        position = arguments.index("--trace")
        if position + 1 >= len(arguments):
            raise SystemExit("Usage: python tools/disassemble.py [rom folder or .zip] [--trace executed.txt ...]")
        trace_paths.append(arguments[position + 1])
        del arguments[position:position + 2]
    source = Path(arguments[0]) if arguments else ROOT / "rom"

    image = game_profile.rom.build_program(game_profile.rom.load_set(source))
    executed, outside = load_trace(trace_paths)
    analysis = Analysis(image, load_symbols(ROOT / "symbols.txt"), executed)
    analysis.trace_outside = outside
    analysis.run()

    out_dir = ROOT / "build" / "listing"
    out_dir.mkdir(parents=True, exist_ok=True)
    write_listing(analysis, out_dir / "orunners.s")
    report = write_report(analysis, out_dir / "report.txt")
    # print everything up to the first detailed section (a title underlined with dashes)
    end = next((index for index in range(3, len(report) - 1) if report[index + 1].startswith("-")), len(report))
    print("\n".join(report[:end]).rstrip())
    print(f"\nListing: {out_dir / 'orunners.s'}\nReport:  {out_dir / 'report.txt'}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
