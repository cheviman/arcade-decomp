"""
Name:        check_scenarios.py
Description: runs every control script on the reference and on the translated game, compares them frame by
             frame, and checks that the static analysis alone finds all the code the reference ran
Version:     0.1.1
Created:     11-10-2026
Modified:    01-11-2026
Author:      Sebastian Toyos

Usage: python tools/check_scenarios.py [NAME ...] [--reference-only] [--native-only] [--translated] [--video]
                                       [--sound] [--jobs N] [--bin DIR] [--out DIR]
  NAME            scripts of tests/controls to run (file names without .txt); all of them by default
  --reference-only  run the scripts on the reference alone (a game with no decompiled C yet): for
                  each, whether it ran to its end, the addresses it executed and how many of them no
                  script before it in the list did; then all of them together, and whether the static
                  analysis finds them all
  --native-only   reuse the reference results already in build/scenarios/ (a script without them
                  still runs on the reference)
  --translated    run the translation scaffold (tools/recompile.py) instead of the decompiled game
  --video         compare the frames too: MAME's video in the reference (video_hashes.txt) against the
                  board's video in the game (game_video_hashes.txt), frame by frame
  --sound         compare the sound too: the reference runs MAME's Z80 and the sound board's chips with
                  the game's timing model (build/sound/timing.txt, tools/decompile_sound.py), the game its
                  own sound program and chips; per frame, the samples and the sound board's memory
                  (sound_hashes.txt against game_sound_hashes.txt); the reference also lists the Z80
                  addresses it executed (sound_executed.txt). With --reference-only the reference's Z80
                  runs cycle by cycle. A game whose sound runs at its own rates has a check of its own
                  (the profile's SOUND_CHECK)
  --jobs N        run N scripts at a time (half the processors by default)
  --bin DIR       the executables to run (build/bin by default): another build of the game
  --out DIR       where the runs go (build/scenarios by default)

For every script: the reference (build/bin/s32ref, or the profile's REFERENCE) writes
build/scenarios/NAME/{executed,called,hashes}.txt, the game (build/bin/GAME_game_headless, from
tools/decompile.py) writes game_hashes.txt, and the two hash lists are compared (with the profile's
STATE_REFERENCE, the game's against the reference state_references.py made from the game's own state). Then the static analysis (tools/disassemble.py, symbols.txt, no traces) is run once,
and every address the reference executed in any scenario has to be among the instructions it found:
the ones that are not are listed by the place they are entered from, which is where symbols.txt or the
analysis falls short.
"""
import importlib
import os
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import game_profile  # noqa: E402  (the game's: its root, its ROM set)

ROOT = game_profile.ROOT
rom = game_profile.rom
# the game's reference (s32ref, kref...); whether its CPU has the static analysis yet (a game whose CPU
# frontend is still to come runs its scenarios on the reference alone), and the modules of its CPU's
# analysis and disassembler (the V70's by default)
REFERENCE = getattr(game_profile, "REFERENCE", "s32ref")
STATIC_ANALYSIS = getattr(game_profile, "STATIC_ANALYSIS", True)
if STATIC_ANALYSIS:
    disassemble = importlib.import_module(getattr(game_profile, "ANALYSIS", "disassemble"))
    dis = importlib.import_module(getattr(game_profile, "DISASSEMBLER", "v60.disassembler"))

CONTROLS = ROOT / "tests" / "controls"
RESULTS = ROOT / "build" / "scenarios"
BIN = ROOT / "build" / "bin"
SOUND_TIMING = ROOT / "build" / "sound" / "timing.txt"
SOUND_CHECK = getattr(game_profile, "SOUND_CHECK", None)
# scenario -> the frame the board's test of its chips runs in: the C has its own (memory.BOARD_TESTS), which leaves none of
# what the board's leaves in the memories it copies, so the state is compared up to it
BOARD_TEST_FRAMES = getattr(game_profile, "BOARD_TEST_FRAMES", {})
# the file of each scenario's state reference made from the game's own state (state_references.py: the game keeps
# its state in its own memories, not the board's), compared whole; None: MAME's state (hashes.txt), up to the board's
# test. The picture's and the sound's references are MAME's either way
STATE_REFERENCE = getattr(game_profile, "STATE_REFERENCE", None)


def executable(name):
    for path in (BIN / (name + ".exe"), BIN / name):
        if path.exists():
            return path
    raise SystemExit(f"{BIN / name}: no such executable")


def run_reference(script, out, video, sound=False, timing=True):
    out.mkdir(parents=True, exist_ok=True)
    extra = ["--video-hashes", str(out / "video_hashes.txt")] if video else []
    if sound:
        extra += (["--sound-timing", str(SOUND_TIMING)] if timing else []) + ["--sound-hashes", str(out / "sound_hashes.txt"),
                                                                             "--sound-trace", str(out / "sound_executed.txt")]
    result = subprocess.run([str(executable(REFERENCE)), "--script", str(script),
                             "--trace", str(out / "executed.txt"), "--calls", str(out / "called.txt"),
                             "--hashes", str(out / "hashes.txt"), "--eeprom", str(out / "eeprom.bin")] + extra,
                            capture_output=True, text=True)
    stopped = [line for line in result.stderr.splitlines() if line.startswith(f"{game_profile.CPU} stopped")]
    if not stopped and result.returncode != 0:
        # the run did not start: the reference says why on its first lines
        stopped = [" ".join(line for line in result.stderr.splitlines() if not line.startswith("[s32]"))[:200]]
    return stopped[0] if stopped else None


GAMES = {"decompiled": (f"{game_profile.BINARY}_game_headless", "game_hashes.txt"),
         "translated": (f"{game_profile.BINARY}_headless", "native_hashes.txt")}


def run_native(script, out, game, video, sound=False):
    name, hashes = GAMES[game]
    sound = sound and not SOUND_CHECK
    extra = ["--video-hashes", str(out / "game_video_hashes.txt")] if video else []
    if sound:
        extra += ["--sound-hashes", str(out / "game_sound_hashes.txt")]
    # a run that writes nothing must not leave an earlier run's hashes to be compared
    for stale in (hashes, "game_video_hashes.txt", "game_sound_hashes.txt", "game_eeprom.bin"):
        (out / stale).unlink(missing_ok=True)
    try:
        result = subprocess.run([str(executable(name)), "--script", str(script),
                                 "--hashes", str(out / hashes), "--eeprom", str(out / "game_eeprom.bin")] + extra,
                                capture_output=True, text=True, timeout=900)
    except subprocess.TimeoutExpired:
        return "did not finish in 15 minutes"
    problems = [line for line in result.stderr.splitlines()
                if not line.startswith("[s32] unmapped write E")]
    return problems[0] if problems else None


def sound_problem(name, out):
    """Where the game's sound is not the reference's, or None: frame by frame or, for a game whose sound runs at its own
    rates, with the profile's check (SOUND_CHECK: a module with check(name), its problem as text)."""
    if SOUND_CHECK:
        found = importlib.import_module(SOUND_CHECK).check(name)
        return f"the sound: {found}" if isinstance(found, str) else None
    differs = compare(out / "sound_hashes.txt", out / "game_sound_hashes.txt")[1]
    return None if differs is None else f"the sound differs from frame {differs}"


def through_sound(name):
    """Whether the game's state parts from the reference's only in what its sound's own rates leave in it: the profile's
    SOUND_CHECK compares the state as well, at the original's cycles with the reference's and at the game's rates with the
    game's."""
    return not isinstance(importlib.import_module(SOUND_CHECK).check(name), str)


def compare(reference_file, native_file, until=None):
    """(frames compared, first frame whose hash differs or None); with 'until', the frames from it on are not compared
    (the board's test of its chips, game_profile.BOARD_TEST_FRAMES)"""
    if not native_file.exists():
        return 0, 0
    reference = reference_file.read_text(encoding="ascii").split("\n")
    native = native_file.read_text(encoding="ascii").split("\n")
    reference = [line for line in reference if line]
    native = [line for line in native if line]
    if until is not None:
        if len(native) != len(reference):
            return len(reference), min(len(native), len(reference))
        reference, native = reference[:until], native[:until]
    for index, (expected, actual) in enumerate(zip(reference, native)):
        if expected != actual:
            return len(reference), index
    return len(reference), None if len(native) == len(reference) else min(len(native), len(reference))


def static_check(names):
    """Executed addresses of the scenarios that the analysis without traces does not decode"""
    image = rom.build_program(rom.load_set(ROOT / "rom"))
    traces = [RESULTS / name / "executed.txt" for name in names if (RESULTS / name / "executed.txt").exists()]
    executed, _ = disassemble.load_trace(traces)
    analysis = disassemble.Analysis(image, disassemble.load_symbols(ROOT / "symbols.txt"))
    analysis.run()
    missing = sorted(address for address in executed if address not in analysis.instructions)
    # where each missing stretch is entered: not the next instruction of another missing one
    entries = []
    previous_end = None
    for address in missing:
        if address != previous_end:
            entries.append(address)
        instruction = dis.decode(analysis.mem, address)
        previous_end = address + instruction.length
    return len(executed), missing, entries


def executed_addresses(out):
    """The addresses a reference run executed (executed.txt)"""
    path = out / "executed.txt"
    if not path.exists():
        return set()
    return {int(line, 16) for line in path.read_text(encoding="ascii").splitlines() if line and not line.startswith("#")}


def reference_only(names, jobs, video, sound):
    """Every script on the reference: whether it ran to its end, what it executed, what it adds"""
    def run(name):
        out = RESULTS / name
        stopped = run_reference(CONTROLS / f"{name}.txt", out, video, sound, timing=False)
        hashes = out / "hashes.txt"
        frames = len(hashes.read_text(encoding="ascii").split()) // 2 if hashes.exists() else 0
        return frames, stopped

    print(f"{'scenario':<28} {'frames':>7} {'executed':>9} {'new':>7}  result")
    seen = set()
    failures = 0
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for name, (frames, stopped) in zip(names, pool.map(run, names)):
            executed = executed_addresses(RESULTS / name)
            new = len(executed - seen)
            seen |= executed
            failures += stopped is not None
            print(f"{name:<28} {frames:7} {len(executed):9} {new:7}  {stopped or 'ran to its end'}", flush=True)
    print(f"\nall the scenarios: {len(seen)} addresses executed")
    if not STATIC_ANALYSIS:
        print(f"static analysis: none yet for the {game_profile.CPU}")
        return 1 if failures else 0
    executed, missing, entries = static_check(names)
    image = rom.build_program(rom.load_set(ROOT / "rom"))
    analysis = disassemble.Analysis(image, disassemble.load_symbols(ROOT / "symbols.txt"))
    analysis.run()
    print(f"static analysis: {executed - len(missing)} of {executed} executed addresses found without traces; "
          f"the scenarios run {executed - len(missing)} of its {len(analysis.instructions)} instructions")
    for address in entries[:40]:
        print(f"  not found: {address:06X}")
    return 1 if failures or missing else 0


def main():
    global BIN, RESULTS
    arguments = sys.argv[1:]
    native_only = "--native-only" in arguments
    game = "translated" if "--translated" in arguments else "decompiled"
    video = "--video" in arguments
    sound = "--sound" in arguments
    only_reference = "--reference-only" in arguments
    if sound and not only_reference and not SOUND_TIMING.exists():
        raise SystemExit(f"{SOUND_TIMING} not found")
    for option in ("--bin", "--out"):
        if option in arguments:
            position = arguments.index(option)
            folder = Path(arguments[position + 1]).resolve()
            if option == "--bin":
                BIN = folder
            else:
                RESULTS = folder
            del arguments[position:position + 2]
    jobs = max(1, (os.cpu_count() or 2) // 2)
    if "--jobs" in arguments:
        position = arguments.index("--jobs")
        jobs = max(1, int(arguments[position + 1]))
        del arguments[position:position + 2]
    names = [argument for argument in arguments if not argument.startswith("--")]
    if not names:
        names = sorted(path.stem for path in CONTROLS.glob("*.txt"))
    for name in names:
        if not (CONTROLS / f"{name}.txt").exists():
            raise SystemExit(f"{CONTROLS / (name + '.txt')}: no such script")
    # what the runs start, before the first of them (with --native-only the reference runs only where it
    # has no results yet)
    if only_reference or not native_only:
        executable(REFERENCE)
    if only_reference:
        return reference_only(names, jobs, video, sound)
    executable(GAMES[game][0])

    def check(name):
        script = CONTROLS / f"{name}.txt"
        out = RESULTS / name
        reused = native_only and (out / "hashes.txt").exists() and (not video or (out / "video_hashes.txt").exists()) \
            and (not sound or (out / "sound_hashes.txt").exists())
        stopped = None if reused else run_reference(script, out, video, sound)
        problem = run_native(script, out, game, video, sound)
        # (the state up to the board's test of its chips, which the game has its own of: the picture and the sound whole)
        frames, differs = compare(out / (STATE_REFERENCE or "hashes.txt"), out / GAMES[game][1],
                                  None if STATE_REFERENCE else BOARD_TEST_FRAMES.get(name))
        video_differs = compare(out / "video_hashes.txt", out / "game_video_hashes.txt")[1] if video else None
        sound_differs = sound_problem(name, out) if sound else None
        # (the EEPROM's words at the run's end, where the reference wrote them: references older than --eeprom have none)
        eeprom_differs = (out / "eeprom.bin").exists() and (out / "game_eeprom.bin").exists() \
            and (out / "eeprom.bin").read_bytes() != (out / "game_eeprom.bin").read_bytes()
        if stopped:
            verdict = f"reference: {stopped}"
        elif differs is not None and not (SOUND_CHECK and through_sound(name)):
            verdict = f"differs from frame {differs}" + (f" ({problem})" if problem else "")
        elif video_differs is not None:
            verdict = f"the picture differs from frame {video_differs}"
        elif sound_differs is not None:
            verdict = sound_differs
        elif eeprom_differs:
            verdict = "the EEPROM's words differ at the end"
        else:
            verdict = "identical"
        return frames, verdict

    print(f"{'scenario':<16} {'frames':>7}  result")
    failures = 0
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for name, (frames, verdict) in zip(names, pool.map(check, names)):
            failures += verdict != "identical"
            print(f"{name:<16} {frames:7}  {verdict}", flush=True)

    executed, missing, entries = static_check(names)
    print(f"\nstatic analysis: {executed - len(missing)} of {executed} executed addresses found without traces")
    for address in entries[:40]:
        print(f"  not found: {address:06X}")
    return 1 if failures or missing else 0


if __name__ == "__main__":
    sys.exit(main())
