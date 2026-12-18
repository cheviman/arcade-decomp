"""
Name:        state_references.py
Description: makes the scenarios' state references from the game's own state: each control script run on the
             decompiled game, its state's hashes frame by frame into build/scenarios/NAME/ (the profile's
             STATE_REFERENCE), which check_scenarios.py compares the game's against from then on
Version:     0.1.0
Created:     18-12-2026
Modified:    18-12-2026
Author:      Sebastian Toyos

Usage: python tools/state_references.py [NAME ...] [--jobs N] [--bin DIR] [--option OPTION] [--replace]
  NAME            scripts of tests/controls (file names without .txt); all of them by default
  --jobs N        run N scripts at a time (half the processors by default)
  --bin DIR       the executables to run (build/bin by default)
  --option OPTION the game's option that writes the hashes of its state (--hashes by default; a build that still
                  projects its state into the board's bytes writes those with --hashes and its own with
                  --state-hashes)
  --replace       write over references that are there (without it a scenario that has one stops the tool before
                  any run)

The references were MAME's until the game kept its state in its own memories alone (struct game as the C keeps
it, struct HOST by what it holds: runtime/src/game.c's native hash). They are made once, from a build whose state
was checked against MAME's frame by frame through the projection, and again only when a change of the C changes
the state on purpose (then the change says why, scenario by scenario). The video's and the sound's references
stay MAME's. A run that stops or writes no frame writes no reference.
"""
import os
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import game_profile  # noqa: E402  (the game's: its root, its executables)

ROOT = game_profile.ROOT
CONTROLS = ROOT / "tests" / "controls"
RESULTS = ROOT / "build" / "scenarios"
STATE_REFERENCE = getattr(game_profile, "STATE_REFERENCE", None)


def executable(folder, name):
    for path in (folder / (name + ".exe"), folder / name):
        if path.exists():
            return path
    raise SystemExit(f"{folder / name}: no such executable")


def make(game, option, name):
    """The scenario's reference written: its frames, or the run's problem as text."""
    target = RESULTS / name / STATE_REFERENCE
    with tempfile.TemporaryDirectory(prefix=f"state_{name}_") as folder:
        hashes = Path(folder) / STATE_REFERENCE
        try:
            result = subprocess.run([str(game), "--script", str(CONTROLS / f"{name}.txt"), option, str(hashes),
                                     "--eeprom", str(Path(folder) / "eeprom.bin")],
                                    capture_output=True, text=True, timeout=900)
        except subprocess.TimeoutExpired:
            return "did not finish in 15 minutes"
        problems = [line for line in result.stderr.splitlines() if not line.startswith("[s32] unmapped write E")]
        if result.returncode or problems or not hashes.exists() or not hashes.read_text(encoding="ascii").strip():
            return problems[0] if problems else f"stopped ({result.returncode}) with no hashes"
        text = hashes.read_text(encoding="ascii")
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text(text, encoding="ascii", newline="\n")
    return len(text.split()) // 2


def main():
    if not STATE_REFERENCE:
        raise SystemExit("the profile names no STATE_REFERENCE: the references are MAME's")
    arguments = sys.argv[1:]
    folder = ROOT / "build" / "bin"
    option = "--hashes"
    jobs = max(1, (os.cpu_count() or 2) // 2)
    for flag in ("--bin", "--option", "--jobs"):
        if flag in arguments:
            position = arguments.index(flag)
            value = arguments[position + 1]
            del arguments[position:position + 2]
            if flag == "--bin":
                folder = Path(value).resolve()
            elif flag == "--option":
                option = value
            else:
                jobs = max(1, int(value))
    replace = "--replace" in arguments
    unknown = [argument for argument in arguments if argument.startswith("--") and argument != "--replace"]
    if unknown:
        raise SystemExit(f"unknown option {unknown[0]}: see the usage at the top of tools/core/state_references.py")
    names = [argument for argument in arguments if not argument.startswith("--")]
    names = names or sorted(path.stem for path in CONTROLS.glob("*.txt"))
    for name in names:
        if not (CONTROLS / f"{name}.txt").exists():
            raise SystemExit(f"{CONTROLS / (name + '.txt')}: no such script")
        if not replace and (RESULTS / name / STATE_REFERENCE).exists():
            raise SystemExit(f"{RESULTS / name / STATE_REFERENCE} is there already (--replace to write over it)")
    game = executable(folder, f"{game_profile.BINARY}_game_headless")
    failures = 0
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for name, found in zip(names, pool.map(lambda name: make(game, option, name), names)):
            failures += isinstance(found, str)
            print(f"{name:<16} {found if isinstance(found, str) else f'{found} frames'}", flush=True)
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
