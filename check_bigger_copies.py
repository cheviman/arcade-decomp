"""Tries decompiler/structure.py's BIGGER_COPIES (the profile's STRUCTURE_BIGGER_COPIES) on made-up functions: no ROM, no game.

    python -B check_bigger_copies.py [functions] [seed] [--broken]

'functions' random control flow graphs (blocks of 1 to 30 statements, gotos, branches, returns, jumps back and into the
middle of loops), each through structured() three ways:
 - with the option off: the tree structured() always gave (the old structured() is in this file; the trees must be the
   same, statement for statement);
 - with the option on: its tree runs the graph's blocks in the same order as the graph does on 40 made-up outcomes (the
   way check_structure.py runs the game's functions), ends the same way, and has no more control variables than with it
   off (a function the option does not change keeps its tree);
 - the function grows by BIGGER_GROWTH statements at most over its usual tree, and the labels it leaves are fewer.
At least a tenth of the functions that leave jumps with the option off must lose some with it on (else the graphs are too
easy, and the check says so). --broken runs the same checks on three versions that take a way it must not (one that grows by
any amount, one that takes a way that leaves more jumps, one that rewrites the usual tree with it off); each must fail.
Exit 1 when a check fails."""
import random
import re
import sys
from pathlib import Path

CORE = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(CORE.parent.parent / "tools"))
sys.path.insert(0, str(CORE))
import game_profile  # noqa: E402,F401  (the game's, for what the core imports)
import check_structure as runs  # noqa: E402
from decompiler import gotos  # noqa: E402
from decompiler import structure  # noqa: E402
from decompiler.function import Block, Function  # noqa: E402
from v60 import ir  # noqa: E402

BIGGER = ((80, 64, 16), (200, 160, 32))
GROWTH = 60
failures = []
NAME = lambda label: f"control_{label}"    # noqa: E731


def check(ok, what):
    if not ok:
        failures.append(what)
        print("FAIL:", what)


def made_up(seed):
    """A random function: label 0 is the entry; each block ends in a jump, a branch or a return."""
    rng = random.Random(seed)
    count = rng.randint(6, 16)
    blocks = {}
    for label in range(count):
        statements = [ir.SetReg(rng.randint(0, 20), ir.Const(rng.randint(0, 9))) for _ in range(rng.choice((1, 2, 4, 9, 18, 25, 35)))]
        roll = rng.random()
        if label == count - 1 or roll < 0.08:
            end = ir.Return()
        elif roll < 0.3:
            end = ir.Goto(rng.randrange(count))
        else:
            end = ir.Branch(ir.Op("ult", (ir.Reg(label), ir.Const(label)), 1), rng.randrange(count), rng.randrange(count))
        blocks[label] = Block(label, statements, end)
    return Function(0, f"made_up_{seed}", blocks)


def reached(function):
    seen, todo = set(), [function.entry]
    while todo:
        label = todo.pop()
        if label not in seen:
            seen.add(label)
            todo.extend(function.blocks[label].successors())
    return seen


def fresh(seed):
    function = made_up(seed)
    keep = reached(function)
    function.blocks = {label: block for label, block in function.blocks.items() if label in keep}
    return function


def usual(function, control_name):
    """structured() as it was before BIGGER_COPIES."""
    tree, labels = structure.structure(function)
    best, chosen = (len(labels), structure.size(tree)), (None, False)
    if labels:
        for way in ((structure.LARGER_COPIES, False), (None, True), (structure.LARGER_COPIES, True), (None, False, True),
                    (structure.LARGER_COPIES, False, True)):
            other, other_labels = structure.structure(function, None, *way)
            found = (len(other_labels), structure.size(other))
            if found[0] < best[0] and found[1] <= structure.size(tree) + structure.LARGER_GROWTH \
                    or found[0] == best[0] < len(labels) and found[1] < best[1]:
                best, chosen = found, way
    return structure.structure(function, control_name, *chosen)


def ways_of(function, structured):
    """The ways structured() ends up writing 'function' by (its last call of structure()), and the tree."""
    seen = []
    original = structure.structure

    def watching(function, control_name=None, *ways):
        seen.append(ways)
        return original(function, control_name, *ways)
    structure.structure = watching
    try:
        tree, _ = structured(function, NAME)
    finally:
        structure.structure = original
    return seen[-1], tree


def shape(tree):
    """The tree as text, without the addresses of the objects that have no fields."""
    return re.sub(r" object at 0x[0-9A-Fa-f]+", "", repr(tree))


def jumps(seed, ways):
    """How many jumps a block cannot write the function leaves written that way (no control variables)."""
    return len(structure.structure(fresh(seed), None, *ways)[1])


def broken_more(function, control_name):
    """structured() that takes the bigger way with the most jumps."""
    tree, labels = structure.structure(function)
    worst = (len(labels), None)
    for way in ((BIGGER[1], False), (BIGGER[0], False)):
        other, other_labels = structure.structure(function, None, *way)
        if len(other_labels) > worst[0]:
            worst = (len(other_labels), way)
    return structure.structure(function, control_name, *(worst[1] or (None, False)))


def broken_rewrites(function, control_name):
    """structured() that takes the bigger copies even with the option off."""
    structure.BIGGER_COPIES = BIGGER
    try:
        return REAL(function, control_name)
    finally:
        structure.BIGGER_COPIES = ()


REAL = structure.structured


def main():
    arguments = [a for a in sys.argv[1:] if not a.startswith("--")]
    count = int(arguments[0]) if arguments else 300
    seed0 = int(arguments[1]) if len(arguments) > 1 else 1
    mode = None
    if "--broken" in sys.argv:
        mode = int(arguments[2]) if len(arguments) > 2 else 0
    gained = tried = odd = 0
    for seed in range(seed0, seed0 + count):
        structure.BIGGER_COPIES, structure.BIGGER_GROWTH = (), GROWTH
        structure.structured = broken_rewrites if mode == 2 else REAL
        try:
            off_ways, off_tree = ways_of(fresh(seed), structure.structured)
        except Exception:
            continue    # (a graph the structurer does not take: not what is checked)
        old_tree, _ = usual(fresh(seed), NAME)
        check(shape(off_tree) == shape(old_tree), f"made_up_{seed}: the option off changed the tree")
        structure.BIGGER_COPIES = BIGGER
        structure.BIGGER_GROWTH = 10 ** 6 if mode == 0 else GROWTH
        structure.structured = broken_more if mode == 1 else REAL
        try:
            on_ways, on_tree = ways_of(fresh(seed), structure.structured)
        except Exception as problem:
            check(False, f"made_up_{seed}: the option on raised {problem!r}")
            continue
        finally:
            structure.BIGGER_COPIES, structure.structured = (), REAL
        problems = runs.compare(f"made_up_{seed}", fresh(seed), on_tree, 40)
        if runs.compare(f"made_up_{seed}", fresh(seed), off_tree, 40):
            odd += 1    # (the usual tree already runs other blocks than the graph: a graph the structurer takes wrong, not the option)
            continue
        check(not problems, "; ".join(problems))
        plain_labels = len(structure.structure(fresh(seed))[1])
        if not plain_labels:
            continue
        tried += 1
        before, after = jumps(seed, off_ways), jumps(seed, on_ways)
        check(after <= before, f"made_up_{seed}: the option leaves more jumps ({before} -> {after})")
        grown = structure.size(structure.structure(fresh(seed), None, *on_ways)[0])             - structure.size(structure.structure(fresh(seed))[0])
        if on_ways != off_ways:
            check(grown <= GROWTH or after == before and grown <= structure.LARGER_GROWTH,
                  f"made_up_{seed}: grew by {grown} statements, {GROWTH} at most")
        if after < before:
            gained += 1
    print(f"{odd} graphs the usual tree already runs wrong (left out)")
    print(f"{count} functions; {tried} leave jumps with the option off, {gained} of them leave fewer with it on")
    check(tried and gained * 10 >= tried, "the graphs are too easy: fewer than a tenth of those that leave jumps gain")
    structure.structured = REAL
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
