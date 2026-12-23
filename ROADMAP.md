# A game's roadmap, and when it is finished

The order every game follows and what each step has to show before the next one, as
[tmntarcade-decomp](https://github.com/cheviman/tmntarcade-decomp) was made. A game copies the table of "The steps" into
its own documents and keeps there where it stands. The tools' commands are in the [README](README.md).

## The rules

- **What the original does, first.** No change for the sake of reading may change what the program does. A round ends with
  every scenario checked again, frame by frame.
- **The ROM is only where the assets come from.** Not a byte of it in the repository or in an executable. The game loads
  the extracted files, each into its own place: it never opens the ROM, never puts an image of it together, and does not
  keep its layout either (addresses as places, chips, banks, mirrors, interleaving).
- **The data before the C.** Each piece of data is found, typed and named before the first C is written, so that the C never
  reads the ROM by address. The two games that wrote the C first had to undo 1137 and 598 such reads afterwards.
- **The generated C is not edited by hand.** A fix goes into the decompiler or into the file of names, and the C is written
  again.
- **Nothing is let by in silence.** What cannot be said otherwise without ceasing to do what the original does is counted
  by the noise report and explained in the game's README. So is anything that still depends on the ROM.

## The steps

| Step | What it gives | Done when |
|---|---|---|
| 0. Reconnaissance | the board, its CPUs and chips, its family, and what an earlier game already solved | it is written down |
| 1. Repository | the rules above, the ROM set and the extracted files ignored by git | `verify_rom.py` finds every file of the set |
| 2. Reference | the original's programs on MAME's cores, with a control script | it runs the attract mode and writes a hash of each frame's state, picture and sound, and the addresses run |
| 3. Scenarios | control scripts for the attract mode, every scene, the ending, the game over, the test mode and the players | the instructions they run are counted, and what they do not run is listed and explained |
| 4. The CPU's frontend | decoder and disassembler | the same as MAME's disassembler at every offset of the program |
| 5. Static analysis | all the code, found without traces | nothing the reference runs is missing |
| 6. Coverage and named data | every byte is code, described data or fill; the assets as files by subject | no byte unexplained in any program (`coverage.py`, `sound_coverage.py`); every read of data the scenarios make falls in a described table; the extractor's `--check` gives the ROM's bytes back |
| 7. Lift and scaffold | the program translated an instruction at a time | the lift agrees with MAME's CPU; every scenario identical |
| 8. The board in C, and a window | memory, interrupts, video and sound in C, the assets by name from the first build, an SDL executable | every scenario identical with picture and sound; no executable holds a stretch of the ROM; a person plays the attract mode and a game |
| 9. The decompiler and its rounds | readable C: structure, types, names, results, comments, files by subject | after each round: every scenario identical, `check_structure.py` with 0 problems, the noise report before and after. The step ends at the measures below |
| 10. Closing | the README ready to publish, the window built again from nothing and played | everything of the next section holds |
| 11. Ports | in a repository of their own, forked from the game's | see "The ports" |

The order is not changed for the sake of having an executable sooner.

## When the decompilation is finished

- [ ] No byte of any program unexplained.
- [ ] Every scenario identical to the reference in state, picture and sound. The game may differ from the arcade machine
      only in its slowdown.
- [ ] `check_structure.py` with 0 problems in every program, the sound's too: it covers the code no scenario runs.
- [ ] No `goto`, no CPU registers, flags or stack in the C.
- [ ] Every function, variable, field, parameter and local with a name, and every function with a comment.
- [ ] No data read through an address of the ROM: `rom_reads` at 0.
- [ ] At least 99 % of the functions and of the lines faithful (`faithful_functions` and `faithful_lines` at 990 or more:
      nothing in them but the leftovers the README accepts), counted over all the game's programs.
- [ ] Each function under that measure with its reason in the README, and each leftover with its number.
- [ ] No executable with a byte of the ROM, and the game running with no ROM at hand.
- [ ] The README's commands tried from a fresh clone, and its numbers those of the last check.

As a measure, TMNT closed with 0 `goto`, 0 `rom_reads`, 474 `mem_access`, 99.3 % of its 2439 functions and 99.8 % of its
lines faithful, and a reason for each of the other 16 functions.

## The ports

They start when the list above holds, in this order:

1. **The first run in C.** The game takes the player's own ROM set and writes the same assets as the Python extractor, byte
   for byte; a pack of them for the devices, which never extract.
2. **The computers' packages:** Windows first, then Linux and macOS, with the continuous integration that builds them.
3. **The devices**, each with a tool that makes its package on the player's computer: Nintendo Switch, Android, Anbernic.
   Raspberry Pi and iOS came after them.

What belongs to a port (wide screen, menus, corrections of the original) stays out of the game's `src/`.
