# arcade-decomp

Tools to decompile arcade games into readable C that does exactly what the original does, checked frame by
frame against MAME: the CPUs' frontends, the decompiler, the static analysis, the checks and the asset
formats, shared by the games decompiled with them, [segasonic-decomp](https://github.com/cheviman/segasonic-decomp)
(SegaSonic The Hedgehog, Sega System 32) and [outrunners-decomp](https://github.com/cheviman/outrunners-decomp)
(OutRunners, Sega System Multi 32). Arcade boards only: a game is its CPUs' code, its board's chips and its
ROM, which this is made for (a PC or console game, with an operating system and its libraries, is not).

The root holds what any arcade game uses; a family of boards gets a folder of its own: `system32/` holds
Sega's System 32 and Multi 32 (the reference that runs the original on MAME's cores; the board in C will
follow), `konami/` Konami's 68000 boards (MAME's `tmnt.cpp` family: TMNT, Cue Brick, M.I.A. and their
successors), and the CPUs and boards of the next families come the same way (Konami's 053248 boards).

Each game keeps this repository in its `tools/core/` (a git submodule: the game's repository holds which
commit of the core it uses, not the core), and its own `tools/game_profile.py` tells the core about it.
Nothing here is a game's: no ROM, no names, no data.

The order a game follows, what each step has to show and when it is finished: [ROADMAP.md](ROADMAP.md).

## What is here

- `v60/`: the NEC V60 and V70's decoder, disassembler and lift into the decompiler's IR (the V70's extra
  instructions too).
- `z80/`: the Z80's decoder, analysis, lift, timing model and C writer, for the sound boards' programs. The
  analysis takes from the profile what differs from System 32's sound board (`SOUND_ENTRIES`,
  `SOUND_CODE_END`), and with `SOUND_FOLLOW_VALUES` follows what the registers hold (`z80/values.py`, no
  traces) into the jumps through them: jump tables, and the handlers a driver keeps in its channels' records.
  `z80/translate.py` is its translation scaffold: the program an instruction at a time, each with its cycles, which goes
  back to the board when an interrupt or a timer is due.
- `m68000/`: the Motorola 68000's decoder and disassembler, ported from MAME's (Musashi's) and checked
  against it at every even offset of a program and of an image of every opcode
  (`konami/reference/compare_m68k_with_mame.py`), with each instruction's operands and control flow; and
  its static analysis (`m68000/analysis.py`): the program's code from its vectors and `symbols.txt`, without
  traces, following what the address registers can hold into the tables of handlers it jumps through. Four
  settings of the profile, off by default (its header says what each does), follow what Sega's programs add:
  `JUMP_SLOTS` (jumps into slots of code, empty slots included), `HANDLER_VARIABLES`, `RAM_AT_TOP` and
  `CODE_IN_DATA` (the routines a game's own data names); and a table's field can be `code=A:self`, an offset from
  the field itself. A
  game uses it with `ANALYSIS = "m68000.analysis"` and `DISASSEMBLER = "m68000.disassembler"` in its
  profile, which `check_scenarios.py` reads (the V70's `disassemble` and `v60.disassembler` by default).
  `m68000/lift.py` lifts every 68000 instruction into the IR with what MAME's core does, its bus cycles in
  its order and widths and every flag; `m68000/interpreter.py` runs that IR, and
  `konami/reference/compare_lift_with_mame.py` runs both from the same random states, the program's
  instructions or every valid opcode (`--all-opcodes`), and the C the translator writes of them too (`--c`).
  `m68000/emit_c.py` writes the IR as C, and `m68000/translate.py` is the 68000's translation scaffold, which
  `recompile.py` runs for a game whose profile says `TRANSLATOR = "m68000.translate"` (with `FRAME_WAIT`, the
  instruction where the game's main loop idles, and `OTHER_FRAME_WAITS`, where else it waits for a frame). With `TIMED`, for a board whose 68000s work on the same
  memory at once, each instruction takes its cycles (`m68000/cycles.py`, checked against what the reference measures) and
  the runtime runs the CPUs in turns; `SYMBOLS`, `GENERATED`, `FUNCTION_PREFIX` and `GENERATED_PREAMBLE` keep several
  programs apart. The 68000's decompiler is `m68000/decompile.py`, which
  `decompile.py` runs for a game whose profile says `DECOMPILER = "m68000.decompile"`: `m68000/function.py`
  splits the program into functions and lifts them into the decompiler's blocks (calls and returns as C has
  them, the jumps through registers as switches of the code they reach, the boot's routines that keep their
  return address in a register as calls), and `m68000/emit.py` writes them over the board's work RAM, which
  the game keeps the other way round so that a big-endian value is a plain C lvalue of a little-endian host
  (the profile's `WORK_RAM_AREA`, `PROGRAM_AREA`, `HARDWARE`, `EFFECT_READ_AREAS`, `INTERRUPT_STACK_SWITCH`,
  `INTERRUPT_SAVES`, `SUPERVISOR_CODE`, `TRAP_STATUS`,
  `SIGNED_CODE_TABLES`). What the registers carry between routines that no call links
  is in globals (`CARRIED_REGISTERS`); with `CARRIED_PUT_BACK`, a function that puts back a register keeps a copy of
  its global, where what it runs changes it, and with `CARRIED_HANDLER_READS` what the interrupts' handlers read of
  the code they interrupt gets to its global too. With `CARRIED_PART_GLOBALS` each part of a register that the code
  carries (its low byte, the byte above, its high word) is a global of its own, or with the parts the profile says
  share one, so that a write of one part keeps nothing of the others (r64 and up, or the register's own number where
  one global holds all its carried parts, each declared in `game.h` with the register and the bits it holds);
  `"auto"` picks the cut of each register (whole, 0-15 and 16-31, 0-7 and 8-31, or the three parts) that leaves the C
  the fewest writes keeping part of a global or putting one value in two, and reads joining two, by what the code's
  writes, reads and copies of the register do (`build/decompile/carried_parts.txt`, with each cut's counts).
  With `CARRIED_JOINS_IN_PLACE` (off by default, nothing without `CARRIED_PART_GLOBALS`) a read of a register that holds
  one carried part in a global and the rest in a local of the function (D5's low byte a callee sets, its other bits
  the function's own) is written once as a copy into the local, `d5 = (d5 & ~0xFFu) | (r5 & 0xFFu);`, and reads the
  local, in place of the join `(d5 & ~0xFFu) | (r5 & 0xFFu)` in every expression that reads it (`decompiler/carried.py`,
  `JOINS_IN_PLACE`; the copy is not repeated in a block while neither the register nor the global is written).
  `check_carried_joins.py` tries it on made-up IR: the programs write what the lifted ones do with it off and on, in every
  layout of the parts, and with it off the IR is the same as `ssriders`' (`--dump`).
  With `POINTERS_BY_USE` (off by default) a parameter register a function passes on as it came in, to a function that
  takes a structure there (a `param` line of symbols.txt, or the same rule one call further), is that structure in the
  function too where its callers say nothing, so that what the function reads through it reads as fields
  (`decompiler/pointers.py`, `ENTRY_BY_USE`): the callees are not told what the function's own use says, and what the
  callers know wins. `check_pointers_by_use.py` tries it on made-up IR: by hand, and on random programs, where with
  the option off everything the typing says is the same as 9bbb9cc's and with it on no typed access changes.
  `POINTERS_BY_USE_RECORDS` (off by default, needs `POINTERS_BY_USE`) does the same for the structures of the program's
  data (`struct NAME SIZE rom`): a cursor a function walks as one of those records (a `param` line, or the same rule one
  call further) is that record in the function too, kept apart from the work RAM's (`by_use_rom`), and neither it nor what
  is worked out from it, a context register's included, is told to the callees. `check_records_by_use.py` tries it on
  made-up IR: with the option off the typing is 27a7101's, with it on no typed access changes and records are added.
  `CONSTANT_ADDRESS_TEMPS` (the profile's, off by default, read by `m68000/decompile.py`): where a register holds the address
  of a variable or a table on every way to it, the sum the lift binds once for a read-modify-write ("addq.b #1, (A6,D7.w)":
  `t = A6 + D7; v = load t; store t, v + 1`) is the constant plus the rest, in the same block, until the register or the
  index is set again, a call or an effect comes, or the temporary is set again (`expressions.table_bases`, `temps`): the
  counter or the field reads as the variable's or the table's element and not as memory by an address in a register.
  `check_address_temps.py` tries it on made-up IR: by hand, and on random programs, where with the option off every
  statement is the same as f7da376's, with it on running the function does the same reads and writes at the same addresses,
  and four versions made worse on purpose (they forget a call, a register or a temporary set again, or let a read of memory
  into the sum) each fail.
  The flags the C keeps as variables (`carry`, `extend`...) are fewer with three settings, each off by default and
  none read by `m68000/decompile.py` (`decompiler/cpu.py`, `flag_options`, takes them from the game's profile for the
  68000 alone): `FLAG_SHIFT_X`, a shift or rotate takes X as an argument only where it uses it (ROXL and ROXR, and the
  others where the count may be 0, which then leave X as it was), so that the chain of routines that only ever rotate
  by 4 stops handing X on to each other; `FLAG_COPIES`, the X a sum, a difference or a shift copies from C is set to
  what C was set to where nothing else reads C (`conditions.fold_copies`); and `FLAG_DIRECT_BRANCHES`, a branch on a
  flag its own block set tests what the flag was set to where that is a plain expression (`conditions.plain_definition`:
  no overflow, no helper, no carry in).
  The casts the C prints that cut or widen nothing are fewer with two settings of the game's profile (the 68000's,
  `m68000/emit.py`), each off by default: `CAST_BOUNDS`, every value `cprint.py` prints knows how many bits it can have
  (`Value.bound`: a variable or field of N bits, a constant, `x & M`, `x >> n`, `b << n`, a sum or a product), so a cut to
  a width it fits in, the `(uint32_t)` before a shift or a sum that cannot reach the int's sign bit, a sign extension of a
  value below the sign bit and a `switch` on a sign extension whose cases are all below it (`emit.py`, `switch_value`)
  are written as the value; and `CAST_IMPLICIT`, a value that goes into a narrower variable (`narrowed`, `stored`) or
  parameter is not cast first, C cuts it as it goes in (MSVC says so only at /W4). `check_casts.py` tries them on made-up
  IR: with both off every program prints as 27a7101's cprint.py and emit.py print it, and with each setting the C, compiled
  and run on edge and random inputs, gives the same value as with them off and as the IR's own evaluator.
  What is left of the CPU in the C is less with these of the profile, each off by default: `BIT_FIELDS`, a value put
  together from parts of others as it is shifted is the "or" of those parts, each moved to its place
  (`decompiler/bit_fields.py`; `check_bit_fields.py` tries it on made-up values); `INNER_ROUTINES`, `{function: {address:
  where its piece ends}}`, a piece of a function entered from several places is a function of its own; `UNREAD_RESULTS`
  and `ANSWERED_RESULTS`, `{function: "d0 a2"}`, what a function leaves in registers and nobody reads, or reads only
  after one of its answers (what reading the program found: the analysis takes it as said), and `RETURNED_RESULTS`,
  which of its results the C function returns; `PARAM_NAMES_STAY`, a `param` line's name stays with the register once it
  is no parameter; `FITTING_POINTERS`, a structure's address known to fit 16 bits is still that pointer; and
  `READ_BELOW_CODE`, the addresses under the code that are data the program reads. A `local` line with `r32` says what
  `memory_sp` points at from there on, for the functions whose stack stays in memory.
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
- `decompiler/`: the decompiler, from the IR to C with no CPU left in it: data flow, signatures, the
  structuring of loops and branches (no goto), variables, the types of pointers (structures, families of
  objects, records of the program ROM, fixed instances), the program's memory by name, and the C writer.
- `disassemble.py`: the static analysis of the main program from `symbols.txt` (no traces), and its listing.
- `decompile.py`, `decompile_sound.py`: the game's C, `src/` and `src/sound/`, from its ROM set, `symbols.txt`
  and `sound_symbols.txt`.
- `native/`: a second stage over that C, for a game that asks for it (Galaxy Force 2's `tools/decompile.py` and
  `tools/decompile_sound.py`): `stage.py` for the main CPUs' programs and `sound.py` for a Z80's. It reads the C into a tree, follows
  its values bit by bit across the functions, and writes the same program with the board left out: pointers to records for
  addresses, C's arithmetic for the board's multiplier and divider or for the Z80's routines, a variable for each value, results
  given back, loops that count. Its settings (`NATIVE_...`, `SOUND_NATIVE_...`) are in the two files' headers, and a file of names
  for the variables it makes goes with them. With a map of the program's memory (`memory.py`, `places.py`, `sound_memory.py`),
  that memory becomes named, typed variables and real pointers, and the original's is made from them only for the tests
  (`images.py`); `hand.py` puts in the functions a game writes by hand.
- `recompile.py`: the translation scaffold the decompiler grew from (the program an instruction at a time):
  the V60's and V70's, or the one the profile's `TRANSLATOR` names.
- `check_structure.py`: the C's ifs, loops and switches run against the program's jumps, every function.
- `noise_report.py`: what the C still has of the CPU and of the ROM's places, against the game's
  `tools/noise_baseline.txt`.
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
- `konami/k053260.py`: a K053260's sample ROM as WAV files and `samples.txt`, and back byte for byte, from the
  samples the game's tools say its driver plays (place, length, PCM or KADPCM, rate): a sample whose bytes
  others' files hold has no file of its own, two files that share bytes must agree on them, and the bytes no
  sample plays are WAVs or lines of their own (Sunset Riders' `tools/sound_assets.py`; The Simpsons' copy is
  to move here). `konami` is a namespace package too.
- `konami/graphics.py`: the K052109's tiles (MAME's charlayout) and the K053244/K053245's sprite cells (its
  spritelayout: four 8x8 blocks at 0, 32, 64 and 96), from the ROMs' bytes to pens and back, and cells laid out on a
  sheet and back (Sunset Riders' `tools/graphics_assets.py`; TMNT's and The Simpsons' tiles are to move here).
- `data_text.py`: a program's data pieces as text by name, and back byte for byte, in a format a CPU sets
  (`Format(order, ref_bytes, place_digits, ...)`: the Z80's little endian with 16-bit refs, the 68000's big endian
  with 32-bit refs): `layout.txt` (where each piece is) and a file a family, a section a piece, its lines
  `u8`/`s8`/`u16`/`s16`/`u32` values, runs (`0xFF*N`) and `ref NAME[+0xN]` addresses, a record's fields as labels;
  the game's tools say the pieces, their names and their lines, and `compare` says what does not come back (Sunset
  Riders' `tools/data_assets.py`; TMNT's and The Simpsons' program data are to move here).
- `sound_data_text.py`: `data_text.py`'s format for a Z80 sound program (Sunset Riders'
  `tools/sound_data_assets.py`; TMNT's and The Simpsons' sound data are to move here).
- `check_scenarios.py`: every control script of the game's `tests/controls/` run on the reference and on the
  game (or the translation scaffold), compared frame by frame (state, and with `--video` and `--sound` the
  pictures and the sound), and the static analysis checked against all the code the reference ran.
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
- `yboard/reference/`: the reference of a game on Sega's Y-Board (Galaxy Force 2): `yref` runs its three 68000s and
  its Z80 on MAME's cores with MAME's sprites, rotation, YM2151 and 315-5218, and writes the hashes, traces and dumps
  its header lists. A turn of a CPU ends between two instructions; `--mame-cycles` gives some instructions the times of
  the core MAME's driver uses, to compare with MAME. It takes the 68000, ymfm and the stand-ins from `konami/reference/` and the Z80 from
  `system32/reference/`.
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

## Using it in a game

The game's scripts in `tools/` (`decompile.py`, `decompile_sound.py`, `recompile.py`, `disassemble.py`,
`check_structure.py`, `noise_report.py`, `coverage.py`, `check_scenarios.py`, `verify_rom.py`,
`render_state.py`, `memory_census.py`) run the core's with the core and the game's tools on
the path; the game's other tools add `tools/core` to their path to import the core's modules. A game takes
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

## Legal

BSD 3-Clause License (see `LICENSE`). `system32/reference/mame/`, `system32/reference/ymfm/`,
`konami/reference/mame/`, `konami/reference/ymfm/` and `yboard/reference/mame/` are MAME's and ymfm's code, BSD 3-Clause too, under
their copyright holders' terms (`mame/LICENSE`, `ymfm/LICENSE`): they go into the reference tools only, never
into a game.
