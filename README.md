# arcade-decomp

Tools to decompile arcade games into readable C that does exactly what the original does, checked frame by
frame against MAME: the CPUs' frontends, the decompiler, the static analysis, the checks and the asset
formats, shared by the games decompiled with them, [segasonic-decomp](https://github.com/cheviman/segasonic-decomp)
(SegaSonic The Hedgehog, Sega System 32) and [outrunners-decomp](https://github.com/cheviman/outrunners-decomp)
(OutRunners, Sega System Multi 32). Arcade boards only: a game is its CPUs' code, its board's chips and its
ROM, which this is made for (a PC or console game, with an operating system and its libraries, is not).

The root holds what any arcade game uses; a family of boards gets a folder of its own: `system32/` holds
Sega's System 32 and Multi 32 (the reference that runs the original on MAME's cores; the board in C will
follow), `konami/` Konami's boards (the 68000's of MAME's `tmnt.cpp` family: TMNT, Cue Brick, M.I.A. and
their successors; and the 053248's of `simpsons.cpp`, whose CPU is in `konami_cpu/`), with what Konami's
games have in common in [konami/README.md](konami/README.md).

Each game keeps this repository in its `tools/core/` (a git submodule: the game's repository holds which
commit of the core it uses, not the core), and its own `tools/game_profile.py` tells the core about it.
Nothing here is a game's: no ROM, no names, no data.

## What is here

- `c_reader/`: a reading of C11 as a compiler makes it, for a computer that has none: preprocessor, types on five computers, the
  language's constraints, each function's flow, the targets of a `CMakeLists.txt`. `faults.py` has a fault of each kind, to try it. A
  game's `tools/check_build.py` runs it
- `v60/`: the NEC V60 and V70's decoder, disassembler and lift into the decompiler's IR (the V70's extra
  instructions too).
- `z80/`: the Z80's decoder, analysis, lift, timing model and C writer, for the sound boards' programs. The
  analysis takes from the profile what differs from System 32's sound board (`SOUND_ENTRIES`,
  `SOUND_CODE_END`), and with `SOUND_FOLLOW_VALUES` follows what the registers hold (`z80/values.py`, no
  traces) into the jumps through them: jump tables, and the handlers a driver keeps in its channels' records.
- `m68000/`: the Motorola 68000's decoder and disassembler, ported from MAME's (Musashi's) and checked
  against it at every even offset of a program and of an image of every opcode
  (`konami/reference/compare_m68k_with_mame.py`), with each instruction's operands and control flow; and
  its static analysis (`m68000/analysis.py`): the program's code from its vectors and `symbols.txt`, without
  traces, following what the address registers can hold into the tables of handlers it jumps through. A
  game uses it with `ANALYSIS = "m68000.analysis"` and `DISASSEMBLER = "m68000.disassembler"` in its
  profile, which `check_scenarios.py` reads (the V70's `disassemble` and `v60.disassembler` by default).
  `m68000/lift.py` lifts every 68000 instruction into the IR with what MAME's core does, its bus cycles in
  its order and widths and every flag; `m68000/interpreter.py` runs that IR, and
  `konami/reference/compare_lift_with_mame.py` runs both from the same random states, the program's
  instructions or every valid opcode (`--all-opcodes`), and the C the translator writes of them too (`--c`).
  `m68000/emit_c.py` writes the IR as C, and `m68000/translate.py` is the 68000's translation scaffold, which
  `recompile.py` runs for a game whose profile says `TRANSLATOR = "m68000.translate"` (with `FRAME_WAIT`, the
  instruction where the game's main loop idles). The 68000's decompiler is `m68000/decompile.py`, which
  `decompile.py` runs for a game whose profile says `DECOMPILER = "m68000.decompile"`: `m68000/function.py`
  splits the program into functions and lifts them into the decompiler's blocks (calls and returns as C has
  them, the jumps through registers as switches of the code they reach, the boot's routines that keep their
  return address in a register as calls), and `m68000/emit.py` writes them over the board's work RAM, which
  the game keeps the other way round so that a big-endian value is a plain C lvalue of a little-endian host
  (the profile's `WORK_RAM_AREA`, `PROGRAM_AREA`, `HARDWARE`, `EFFECT_READ_AREAS`, `INTERRUPT_STACK_SWITCH`,
  `SUPERVISOR_CODE`).
- `konami_cpu/`: Konami's own CPU (the 052001 and the 053248, a 6809 with Konami's opcodes: The Simpsons,
  Vendetta...): its decoder and disassembler, ported from MAME's (`6x09dasm.cpp`, konami_disassembler) and
  checked against it (`konami/reference/compare_konami_with_mame.py`: every offset of every program bank as
  the CPU sees it, in its window with the fixed program above, and of an image of every opcode with every
  postbyte), with each instruction's operands (the indexed postbyte's forms, which cover the 6809's direct and
  extended modes too) and control flow (EXG and TFR as the CPU takes them, by the postbyte's bit 7). Its
  addresses are the CPU's 16-bit ones: the program's banks are the caller's. And its static analysis
  (`konami_cpu/analysis.py`, `ANALYSIS = "konami_cpu.analysis"`): the program's code from its vectors and
  `symbols.txt`, without traces, by places (the program region's offsets: a bank's window resolved), following
  the bank the code chooses (SETLN with an immediate, or the byte the program keeps it in, the profile's
  `BANK_SHADOW`) and what A, B, X, Y and U can hold into the tables it jumps through: an index scaled by ASLA,
  added signed as the CPU does (tables run back from their address for a negative index), cursors in tables
  of records, and a table of banks beside a table of code addresses by the same index (each handler in its own
  bank); a value some way into a block leaves unknown stays unknown when the ways meet, and few values are
  followed a register (a loop's pointer would walk its code again for each).
- `decompiler/`: the decompiler, from the IR to C with no CPU left in it: data flow, the values registers can
  hold where the code reads them, signatures, the structuring of loops and branches (no goto), variables, the
  types of pointers (structures, families of objects, records of the program ROM, fixed instances), the
  program's memory by name, and the C writer. A last
  step a profile turns on (`OPEN_RAM`, for the 053248 so far; `open_ram.py`) writes the work RAM as one C structure
  laid out as the board's, in both byte orders, and the records' addresses as pointers. For the 053248,
  `wide_sums.py` makes one sum of what the CPU adds in two steps with a carry: a 24-bit place and its speed
  (ADDD, then ADCA), and the decimal sums (ADDA or ADCA, then DAA); `wide_shifts.py` one step of a shift of D or a sum
  with a byte done a byte at a time (ASRA, RORB), and `sign_tests.py` one test of a signed comparison whose overflow both
  its sides ask for; `high_params.py` hands a routine that takes a
  number in A that byte, not D; and `joined_halves.py` keeps in one variable a 16-bit value that the function would keep
  in two, its bytes in A and B or on the stack. With `cprint.py`'s `PLAIN_C` (the 053248's) the C leaves out what says
  nothing (and `copies.py`, the profile's `NO_COPIES`, the copies of a variable that say nothing: a constant or a
  variable is read where its copy was, and the answers one flag's variable keeps are a variable each, by the name of what
  each says): one shift for several, no cast an `int` does not need, `-x` for `0u - x`; and a jump through a table of words
  is a `switch` on the number, not on the number doubled.
- `board_calls.py` (the profile's `BOARD_CALLS`, for the 053248 so far): a last step, for a game with a runtime of
  its own in place of its board. What the program does to the chips is written as what the game wants of them, by the
  rules the profile gives (pieces of C, compared as trees), and the functions that only served the board go apart, to
  `board/`. It stops at a rule that finds nothing, at a variable whose value a rule took away and at a name of the board
  that is left.
- `leftovers.py` (the profile's `LEFTOVERS`, for the 053248 so far): after it, what the CPU's registers still left in
  the C, gone where the function itself shows it says nothing: the two halves of a value put together again, a result
  written back as it was, the one result of a routine that wrote it back before several returns (it returns it now), and
  the high byte of a word handed back of which every caller, looked at one by one, reads the low byte alone. What only
  the game's data can tell is a rule of the profile, with how many times it is there.
- `handed.py` (the profile's `HANDED`, for the 053248 so far): after it, the globals `carried.py` made of what a routine
  leaves in a register for another, as parameters of the routines that read them, followed through the whole program.
  It stops at a routine that would read what an earlier one, not its caller, left there.
- `demand.py` and `steady.py` (the profile's `DEMAND`, for the 053248 so far): after them. What no routine reads of
  what the others give it, gone: results, parameters, pointers to a caller's variable, and what is put in a variable for
  no one, worked out for the whole program from what is really used, knowing which value a flag says not to read. And
  what a routine hands back as it was given it: a pointer whose value is on every way out the one it had is that value,
  and one left with what another parameter was is not there.
- `records.py` (the profile's `RECORDS`, for the 053248 so far): the last one. The variables that only hold the address
  of a record of the program's data, or of a list of plain values, as pointers to it, and the data they are given by
  name; it works out for the whole program what type each is, and leaves an address where a sum could go round at 16
  bits, where a step is no whole record, and in the functions that choose the bank they read through, unless the data
  are always there or in the function's own bank. A parameter that points at the caller's address is a pointer to its
  pointer. The profile may name the structures that are plain lists (`RECORDS = {"bytes": (...), "words": (...)}`) and
  give a function rules of its own (`"functions"`, as `leftovers.py`'s). Where the state keeps a place in the data, the
  C gives it the pointer's (`data_place(script)`), which the game's runtime works out.
- `plainer.py` (the profile's `PLAINER`, the names of the passes in their order; for the 053248 so far): after it, the C as
  a person would write it, one kind of leftover a pass, each over the whole program: `places.py` (places the C has as
  numbers), `fields.py` (two fields moved as one word), `halves.py` (a variable that carries two values), `indexes.py`
  (a table by its entry's number), `loops.py`, `banks.py` (which data a place is of, not the bank that was chosen),
  `numbers.py` (the numbers that have a name), `casts.py` (signs, and the casts that change nothing), `bytes.py` (a byte of a
  word written alone), `results.py` (results, not places to write them), `flags.py` (`bool`), `links.py` (a record that leads
  to another, in one place), `board.py` (cells drawn, records cleared and copied), `units.py` (frames, pixels, speeds,
  headings), `repeated.py` (the same code once, long functions in parts), `requests.py` (an entry that jumps by a number its
  caller has just put), `pairs.py` (a word that is two things), `masks.py` (a switch's number not cut to seven bits; it
  follows who puts what in every byte of the memory), `carry_bits.py` (a carry that is always 0), `heads.py` (results nobody
  asks for, parameters nobody reads), `wholes.py` (halves and sums of bytes as whole numbers; what only the plays show is a
  rule, and the pass writes the C that asks it), `second_names.py` (a function that only calls another), `literals.py` (no
  `u` where it changes nothing) and
  `declared.py` (variables where they are first set). What only a game
  can tell them is in its `plain_rules/`, a file for each; a rule that matches nothing stops the run.
- `native.py`, `state_variables.py`, `scratch.py`, `cells.py`, `by_name.py` (passes of `PLAINER` too): the state as one plain C structure with
  pointers in it, what is only of one function out of it, the screen by columns and rows, and the data by their names.
- `record_variants.py`: the program data's records of several sizes (a stream of commands, `symbols.txt`'s `variant` lines) as
  records of one size, each member in a place of its own.
- `variants.py`: the other versions' own functions, written in the C's own style in the game's `variants/`, each behind a rule that is asked when
  the game runs. `versions.py` and `konami_cpu/versions.py` name what a version has by comparing it with one that is named already, and
  `merge_versions.py` makes one tree of the C of several.
- `complete.py`: the last step, for a program that is to be a game of its own: what it had only because it was an arcade's out, and the game's own
  in its place, by the files of the game's `plain_rules/complete/`. `record_kinds.py` writes what the data are made of for who loads them.
- `disassemble.py`: the static analysis of the main program from `symbols.txt` (no traces), and its listing.
- `decompile.py`, `decompile_sound.py`: the game's C, `src/` and `src/sound/`, from its ROM set, `symbols.txt`
  and `sound_symbols.txt`.
- `recompile.py`: the translation scaffold the decompiler grew from (the program an instruction at a time):
  the V60's and V70's, or the one the profile's `TRANSLATOR` names.
- `check_structure.py`: the C's ifs, loops and switches run against the program's jumps, every function.
  `plain_check_structure.py` (the profile's `STRUCTURE_CHECK`) follows them through the passes after the writer too.
- `check_wide_sums.py`: the blocks `wide_sums.py` and `wide_shifts.py` change, before and after, from random registers and memory.
- `check_handed_values.py`: the same for whole functions, the ones whose way of taking a value the 053248's generator
  changes and the ones whose halves it joins (these also with every branch going either way); the generator runs it
  itself, and writes nothing if one does something else.
- `noise_report.py`: what the C still has of the CPU and of the ROM's places, against the game's
  `tools/noise_baseline.txt`; and how many places it still has as numbers (`address_uses`, `addresses_taken`).
  A game whose C is the one `plainer.py` and `complete.py` write names its own measure in the profile
  (`NOISE_REPORT = "plain_noise_report"`): `plain_noise_report.py`, which also counts what those passes are to take out.
- `coverage.py`: every byte of the program ROM classified as code, data or fill, with the profile's
  `ANALYSIS`; with `--reads`, the bytes the reference read as data in the scenarios (`--rom-reads` of
  `s32ref` and `kref`) too, and the code it read as data; with the profile's `DATA_WALK` (a module of the
  game's tools), what the game's engines read, walked from the code, counts as described data. A CPU whose
  addresses depend on a bank says, through its analysis module, which places each instruction names
  (`named_by`), how long its pointers are (`POINTER_SIZE`) and which words point at a place (`pointers_to`);
  a ROM set with `CODE_AREAS` says which chips hold code, and with `RESIDUE_BANK_SIZE` what a bank kept of
  another (the assembler's buffer, never cleared: the same bytes at the same offsets as known code or data,
  at a bank's end or in a gap between its pieces, and not next to bytes the game reads) is fill.
- `sound_coverage.py`: every byte of the sound program classified as code, described data (the tables,
  records and pointers `sound_symbols.txt` describes, and what the profile's `SOUND_DATA_WALK` reads from
  them: the music) or fill; with `--trace` and `--reads` (`kref --sound-trace` and `--sound-rom-reads`), the
  executed code the analysis finds without traces, and the bytes read as data that nothing describes (a
  banked board's reads of its banks, past the program, are left to the game's sound data walk). A `jumps`
  line with `slot=OO` (`z80/analysis.py`) gives a table of routines the program stores in that word of its
  records through a pointer the walk does not follow (The Simpsons' instruments).
- `data_formats.py`, `asset_formats.py`: the program's data as text, and the graphics and samples as PNG and
  WAV files, and back, byte for byte. `formats/common.py` holds the data formats' helpers; `formats` is a
  namespace package (no `__init__.py`), so the game's `tools/formats/` adds its own formats to it.
- `check_scenarios.py`: every control script of the game's `tests/controls/` run on the reference and on the
  game (or the translation scaffold), compared frame by frame (state, and with `--video` and `--sound` the
  pictures and the sound), and the static analysis checked against all the code the reference ran.
- `select_scenarios.py`: which scenarios a change has to run again, the working tree against the state last
  verified (a copy in the game's `build/verified/`, or a commit): the C function by function, comments and
  names apart, with the declarations and the structures' members; the loaded data, by its bytes and by where
  the loader lays out its values; the runtime and the build's files by their hashes. A function that changed
  needs the scenarios whose reference run executed it, data that changed the ones in which the original read
  it (`width_census.py run`), the runtime every one. `--run` runs them, `--big-endian` for a big-endian build.
- `big_endian_scenarios.py`: the control scripts on the game built for a big-endian processor, under an
  emulator (`qemu-ppc`, or the profile's `BIG_ENDIAN_EMULATOR`; through WSL on Windows), each frame's picture
  and sound samples against the reference's results.
- `verify_rom.py`: the player's ROM set checked file by file (CRC32 and SHA-1).
- `render_state.py`: a board state the reference saved, its text layer and tilemap pages drawn as PNG.
- `memory_census.py`: which of the board's memories each line of the C that reaches memory through an
  address reaches, over the scenarios (a build of the game with its census on).
- `system32/reference/`: the reference of a System 32 or Multi 32 game, which the scenarios compare the game
  with: `s32ref` runs the original program on MAME's V60 core against the game's board model, with MAME's
  System 32 video and its sound board (MAME's Z80, the sound chips, ymfm's YM3438), and writes each frame's
  hashes (state, picture, sound) and the addresses it executed; `oracle` and `oracle_z80`, MAME's
  disassemblers, against which `compare_with_mame.py` and `compare_z80_with_mame.py` check `v60/` and
  `z80/` at every byte; `pcmcheck`, the game's MultiPCM against MAME's. `reference.cmake` builds them: the
  game's CMake includes it, after its board runtime (`s32runtime`) and with its data library
  (`S32_GAME_DATA`). MAME's and ymfm's sources are in `mame/` and `ymfm/`. Today they are Multi 32's
  (OutRunners': two screens, the MultiPCM).
- `konami/reference/`: the reference of a game on Konami's 68000 boards: `kref` runs the original program
  on MAME's 68000 core against the game's board model (its runtime's `tmnt/machine.h`), with frame timing
  by default as `s32ref` (the board's next frame where the game's main loop idles, its runtime's
  `tmnt/frame.h`; `--timing cycles` keeps MAME's pace), and writes each frame's state hash, the addresses it executed and the ones it called, where each jump through a register
  went (`--jumps`, to find what the static analysis misses), the fixed layer as text and the
  board's memories, with MAME's video (`video/kvideo.cpp`) each frame's picture hash and frames as BMP,
  and with its sound board (`sound/ksound.cpp`: MAME's Z80, K007232 and uPD7759, ymfm's YM2151, the title
  music) each frame's samples and sound RAM hashes, the sound as a WAV, the Z80 addresses executed, the
  sound program's bytes it read as data (`--sound-rom-reads`) and the commands the 68000 gave it
  (`--sound-commands`);
  `oracle_m68k`, MAME's 68000 disassembler, which `compare_m68k_with_mame.py` checks `m68000/` against
  (every even offset of the game's program and of an image of every opcode); `oracle_m68k_step`, MAME's
  68000 core running one instruction at a time from given states, and `lift_check_m68k`, the translator's C
  of the same instructions, which `compare_lift_with_mame.py` checks the lift against. `reference.cmake` builds
  them: the game's CMake includes it after its board runtime (`K_GAME_RUNTIME`). MAME 0.289's sources are
  in `mame/` (the 68000 core, whose handlers `m68000gen.py` writes from `m68000.lst` at build time, the
  direct ones only; util's bitmap and palette and emu's drawgfx and tilemap; the `tmnt.cpp` driver and its
  video chips, the K052109 and the K051960; the K007232, the uPD7759 and the YM2151) and ymfm's OPM in
  `ymfm/`; the Z80 core is `system32/reference/mame/z80`'s. `stub/emu.h` stands in for MAME's framework
  around the 68000, `video/emu.h` around the video and `sound/emu.h` around the sound board, which
  `video/kvideo.cpp` and `sound/ksound.cpp` compile unchanged inside namespaces of their own. For a board on
  Konami's own CPU, the 052001 and the 053248 (a 6809 with Konami's opcodes: The Simpsons, Vendetta...), the
  game sets `K_CPU 053248` and `reference.cmake` builds MAME's 6809 core with Konami's opcodes (`mame/m6809`,
  its steps written from `m6809.lst` and `konami.lst` by MAME's `m6809make.py` at build time) on
  `stub6809/emu.h`, whose bus tells each read as an opcode, an argument or data, and `oracle_konami`, MAME's
  disassembler of that CPU, against which its frontend is checked. Its `kref` (`kref_053248.cpp`) runs the
  original program on that core against the game's board model (its runtime's `simpsons/machine.h`: the
  banks the CPU's SETLN chooses, the palette's and the sprite RAM's views, the K052109's IRQ, the sprite DMA's
  FIRQ, the ER5911 EEPROM) at MAME's pace, with its sound board (`sound/ksound_053260.cpp`: MAME's Z80 and
  K053260, ymfm's YM2151, the Z80's NMI from the K053260's SH1), and writes each frame's state and sound
  hashes, the places executed and called (the program ROM's offsets, the bank resolved), where each computed
  jump went (`--jumps`), the ROM bytes read as data (`--rom-reads`), the fixed layer as text, the sound as a
  WAV, and with its video (`video/kvideo_053246.cpp`: MAME's K052109, K053246/K053247 and K053251 as
  `simpsons.cpp` draws them, after VBLANK) each frame's picture hash and frames as BMP. `mame/` holds MAME
  0.289's K053246/K053247 (`konami/k053246_k053247_k055673`), K053251, K053260 (`sound/`), serial EEPROMs
  (`machine/eepromser`) and `simpsons.cpp` driver.

## A game's profile

The game's `tools/game_profile.py` is imported before anything else: it puts this repository on the path,
and gives the core

- `ROOT`, the game's repository; `rom`, its ROM set's module (`load_set`, `build_program`, `build_sound`,
  `PROGRAM_AREAS`, `canonical_address`, `ProgramMemory`);
- `GAME`, `ROM_SET_TITLE`, `CPU`, `GUARD`: what the generated files say of the game; `BINARY`, the prefix of
  its executables (`sonic_game_headless`, `orunners_headless`); `REFERENCE`, its reference's executable
  (`s32ref` by default, `kref`), and `STATIC_ANALYSIS`, false while its CPU has no frontend here yet (its
  scenarios then run on the reference alone);
- the decompiler's settings, which it writes into the core's modules: the structures the game keeps
  (`pointers.STRUCTS`), what the registers the whole program shares hold (`signatures.CONTEXT`,
  `pointers.CONTEXT_KINDS`), the base of its variables, its object handler's slots, the fixed structures and
  blocks of variables, how its frame-wait loop takes interrupts, its sound chip (`SOUND_HARDWARE`)...

Each module keeps neutral defaults, and says which of its settings a profile gives.

## The game's state

A profile that sets `memory.STATE` (OutRunners: `"game"`) gets the work RAM as one structure, the game's
state, which the C reaches through a pointer of that name: its variables at their places
(`game->frame_count`) and the blocks `memory.STATE_BLOCKS` names between them (`game->screen_1`,
`game->race_copies[player]`), laid out as the board has it, so that each frame's state still compares byte
for byte with the original's. `src/ram.h` declares it, with static asserts on its size and on its blocks'
places. A structure inside another is a member of it (`member STRUCT OFFSET NAME INNER[N]` in
`symbols.txt`: `&screen->car`).

The first step out of that model: a profile that sets `memory.HOST` (OutRunners: `"world"`) keeps the variables
`memory.HOST_VARIABLES` names in a structure of their own in the host's memory (`world->game_frame_count`), the
ones the code reaches only by name. The state's structure keeps their places, where the generated
`world_project` puts them (`table.c`: the runtime calls it for the state's hash each frame) and `world_unproject`
takes them back; the functions `memory.HOST_SYNCED` names, which reach memory by its address, open the runtime's
window around their body (`world_ram_begin`, `world_ram_end`), while which the variables are in the work RAM. Such
a variable has no `NAME_ADDRESS`, so that a use of its address does not compile, and the decompiler stops when one
is read or written with the next ones at once (`AS16`).

Where the code reaches a structure the C keeps a pointer, not an address: in the registers the whole
program shares (`pointers.CONTEXT_KINDS`: `current_object->state`); in a function's own variables,
parameters and results that point at one structure of the state or one record of the program ROM (`struct
object *object`, `const struct sprite_animation *animation`, read in place in the game's data); and in a
variable that walks its record, reading one field and moving on to the next, as a pointer to the record it
is in (`place->width` where the original reads 2 bytes past the place it moved to; its steps within the
record go, `place++` takes it onto the next record), and where the original holds its address while it
points into the record, the C takes the address of the field there
(`address_of(&road_row_record->hit_box_along)`); a variable that walks an array of plain values is a pointer
to its values (`uint8_t *race`, `race[0]`, `race++`), from the table, variable or field it starts at.

The game's runtime gives what that C calls, and takes what it gives:

- `game`, a pointer to the state, which the runtime may put anywhere (several of them, one at a time);
- `ram(address)`: the place an address the code works out reaches, in the state or in another of the
  board's memories;
- `address_of(pointer)`: the address the original holds for the place a pointer the C keeps points at (in
  the state, its work RAM address; in another of the board's memories or in the program's data, its
  address there; for NULL, 0), where the C still needs the number; and the other way, `pointer_to(address)`
  for a place of the state or of the board's memories, `rom_pointer(address)` for one of the program's
  data, read in place;
- `game_context` (from the C): the registers the whole program shares, each one's variable and whether the
  C keeps a pointer in it, for the runtime's tasks to keep and start with.

`noise_report.py` counts what still keeps the state in the board's memory model (`MODEL`: structures
reached by casting an address, addresses used as values, functions kept as their address, tables reached
through an address, places worked out within a page, memory moved by its address, and the conversions
between the pointers the C keeps and the addresses the original holds), and the share of the game's
functions and lines of code with none of it.

## Using it in a game

The game's scripts in `tools/` (`decompile.py`, `decompile_sound.py`, `recompile.py`, `disassemble.py`,
`check_structure.py`, `noise_report.py`, `coverage.py`, `check_scenarios.py`, `verify_rom.py`,
`render_state.py`, `memory_census.py`, `select_scenarios.py`, `big_endian_scenarios.py`) run the core's with
the core and the game's tools on the path; the game's other tools add `tools/core` to their path to import the core's modules. A game takes
the core with

```bash
git submodule add https://github.com/cheviman/arcade-decomp tools/core
```

and a newer core (checked on every game that uses it: its scenarios frame by frame, its structure check)
with

```bash
git submodule update --remote tools/core
```

and a commit of `tools/core`. A clone of a game takes its core with `git clone --recursive`, or
`git submodule update --init` in a clone made without it.

## A port's wider screen

A decompilation whose port shows a wider screen than the board's (WIDE: 16:9, 20:9, 16:10) names every place where
the code takes an object away, stops it, keeps it in or pushes it back at a side of the screen, by the edge and the
margin past it, instead of leaving the board's numbers. The port moves them all at once by its sides, and nobody has
to find them area by area from players' reports.

The Simpsons' port fixed WIDE's edges one report at a time (issues 24, 29, 31, 32, 34, 35) until the 36 places were
named (simpsons-decomp ce5a2e6). TMNT's issue 30: the skateboards' helicopters that come in at the left were put
past the wider screen's side, where the game's screen x, unsigned, went under 0: the game read it as past the right
edge, flew them away from the turtles and never took them off, and the area never ended.

In the core, `symbols.txt` lines name the comparisons. `constant FUNCTION VALUE NAME(ARGS)` is a number the function
compares with, written as a macro of the runtime's (ram.h does not define it); for a signed compare. `window
FUNCTION LOW HIGH MACRO ARG...` is an unsigned 16-bit test of a value against LOW-HIGH (HIGH not in it), written
`MACRO(value, ARG...)` or `!MACRO(...)` for outside; for an unsigned compare: x < HIGH is the window from 0, and 0
is where an x left of the screen wraps, so the window's start moves left with the side too. The decompiler stops on
a line the C does not use.

In the game, `runtime/include/game/support.h` defines `SCREEN_LEFT` and `SCREEN_RIGHT` (the board's edges in the
game's screen x: 0x40 and 0x180 in The Simpsons, 0x60 and 0x1A0 in TMNT), `SCREEN_MORE_LEFT` and `SCREEN_MORE_RIGHT`
(0 on the board; `screen_more_left` and `screen_more_right` in a port's console build), `PAST_LEFT(margin)`,
`PAST_RIGHT(margin)` and `X_BETWEEN(x, from, to)`, and `SCREEN_SPAN(left, right)` where the code keeps an x less the
left limit to compare (The Simpsons').

What is named is removal, stop, keep-in, push-back at an edge or past it. What keeps its number are the places
inside the screen (a door that opens at the middle, a soldier who turns 0x60 in from the edge), which are the play's
pace, and what a port decides to keep as the board's (where the Foot soldiers attack from, in TMNT).

The port sets `screen_more_left` and `screen_more_right` to its sides at each frame's end; a function it replaces
that must keep the board's edges calls the original with them at 0; a replacement the macros now do is dropped.

The check is the scenarios identical (on the board the numbers are the same), and a port's headless check that
reports the objects put in or gone in the sides' sight, with every area run in each WIDE against 4:3.

## Projects built with it

Each decompilation verified frame by frame against MAME, and its native port:

- **SegaSonic The Hedgehog** (Sega System 32):
  [segasonic-decomp](https://github.com/cheviman/segasonic-decomp) and
  [segasonic-port](https://github.com/cheviman/segasonic-port).
- **OutRunners** (Sega System Multi 32): [outrunners-decomp](https://github.com/cheviman/outrunners-decomp) and
  [outrunners-port](https://github.com/cheviman/outrunners-port).
- **Teenage Mutant Ninja Turtles** (Konami's 68000 board):
  [tmntarcade-decomp](https://github.com/cheviman/tmntarcade-decomp) and
  [tmnt-port](https://github.com/cheviman/tmnt-port).
- **The Simpsons** (Konami's 053248 board): [simpsons-decomp](https://github.com/cheviman/simpsons-decomp) and
  [simpsons-port](https://github.com/cheviman/simpsons-port).

And by others:

- **DonPachi** (Cave, 68000): [DonPachi Recomp](https://github.com/CapsLock4284/DonPachi-Recomp) by CapsLock4284,
  for Windows and Linux, with the board's slowdown put back cycle for cycle.

Made something with it? Open an issue and it goes on this list.

## Legal

BSD 3-Clause License (see `LICENSE`). `system32/reference/mame/`, `system32/reference/ymfm/`,
`konami/reference/mame/` and `konami/reference/ymfm/` are MAME's and ymfm's code, BSD 3-Clause too, under
their copyright holders' terms (`mame/LICENSE`, `ymfm/LICENSE`): they go into the reference tools only, never
into a game.
