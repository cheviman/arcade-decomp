# license:BSD-3-Clause
# copyright-holders:Sebastian Toyos
"""
Name:        versions.py
Description: carries a game's symbols over to another version of the same program (another ROM set of the same
             board): the base's places matched to the version's, instruction by instruction, for each of its CPUs
Version:     0.1.0
Created:     25-11-2026
Modified:    28-11-2026
Author:      Sebastian Toyos

Usage: python tools/match_version.py VERSION_ROM [--base BASE_ROM] [--from SET] [--out DIR]   (the game's shim)
       For each program the game's profile lists (VERSION_PROGRAMS: the CPU's versions module, its symbols file and
       the ROM module's builder: symbols.txt for the main CPU, sound_symbols.txt for the sound CPU), writes DIR/NAME
       (the base's symbols with their places moved to the version's, and the version's own lines, versions/SET/NAME,
       after them), DIR/PREFIXreview.txt (what could not be carried, and the version's functions no base function's
       name went to) and DIR/PREFIXplaces.txt (each base function's and named data's place, and the version's), PREFIX
       the name's before 'symbols.txt' ('sound_' for sound_symbols.txt). DIR is build/versions/SET by default.
       versions/SET/NAME holds the version's own lines, 'drop NAME' for a base function the version has not though
       its code was paired (its lines are not carried) or for base data the version has another shape of (a table
       of more entries: its data, table and jumps lines are not carried, the version's own give it), and 'drop struct
       NAME' for a structure the version gives its
       own shape (its own struct and field lines then).
       --from SET carries from another version instead of the base: its ROM (rom/SET.zip) and the symbols
       match_version wrote for it (build/versions/SET/NAME, the base's carried and its own), its own places
       (versions/SET/profile.py) the ones the version's are checked against: a version made from another (the 2
       players Japan version from the 2 players World one) is closer to it than to the base, and takes its names.

A version of a program is mostly the same code, moved: a routine put in or taken out moves everything after it in its
bank, so the addresses the code holds change while its instructions do not. Both programs are analysed without traces
(the base with its symbols, the version with its own lines), and their instructions compared, area by area (each
bank, and the fixed program), by their shape: the instruction and its operands without the values that name places of
the program (what the CPU's model says moves: an address loaded, an absolute operand, a branch's target). A run of
three instructions or more of the same shape in both is the same code; between two such runs, as many instructions of
the same kind in both are too (the same instruction with another constant: a count, a coordinate). A base function no
run reached is looked for in the whole version by its bytes, with those operands left out, once: a routine moved to
another bank. A CPU whose analysis follows a table of code only by its line (the Z80's jumps: CODE_TABLE_KINDS) has
its version analysed and matched again with the tables the first match carried: code of one shape repeated (effect
after effect) is told apart once the version's analysis has it all, as the base's has.

The data a pair of instructions names (the analysis' named_by: the tables and values the code loads the address of)
is the same data in both: what the base's instruction names at an address, the version's names at its own. A place of
the symbols neither code nor named data is looked for by its bytes near where the places around it moved to. What is
left is the review's.

What a CPU's model gives (konami_cpu/versions.py, z80/versions.py: CPU): analyse(image, symbols) (an analysis with
instructions {place: instruction}, named_by {place: the places it names}), decode(analysis, place),
functions(analysis), area_of, names_program, shape, kind, kept (which bytes of an instruction do not move),
target_place, operand_value, cpu_of, bank_of, place_from, FLOW_JUMP and FLOW_RETURN, load_symbols(path), and for the
symbols' lines: TOKEN (a place in a line), FOUR (an address that is no place: RAM), is_place(value), place_text(place),
CODE_KINDS and DATA_KINDS (and CODE_TABLE_KINDS, if any).
"""
import importlib
import re
import sys
from bisect import bisect_left
from collections import Counter, defaultdict
from difflib import SequenceMatcher
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import game_profile  # noqa: E402  (the game's: its root, its ROM set)

ROOT = game_profile.ROOT
rom = game_profile.rom
RUN = 3                         # instructions of the same shape in a row that are the same code
PAIR_SHARE = 3                  # a version function is a base function's when 1 in this many of its instructions went
                                # there in runs, more than to any other
GAP_MOST = 64                   # instructions on either side of a gap between two paired ones that are aligned
LOCAL_SLACK = 64                # how much further from its function's start a local's site can be in the version
LONE_KNOWN = 8                  # bytes a function's pattern has to keep to be looked for alone
MOVED_CODE_MOST = 2000          # the most instructions a moved row's routine and what follows it are followed for
SLOT_ALIKE = 4                  # instructions alike at the start of a jump table row's target and of its pair's
SURE_KNOWN = 12                 # and to be sure of where it is when it is found once
NEAR = 0x800                    # how far from where its neighbours moved a place of data is looked for
MOVED_ENTRY_MOST = 6            # instructions of its own the version may put in place of a function's first ones
# the programs a version of the game has: (the CPU's versions module, its symbols file, the ROM module's builder)
PROGRAMS = getattr(game_profile, "VERSION_PROGRAMS", (("konami_cpu.versions", "symbols.txt", "build_program"),))


def masked_pattern(cpu, image, analysis, places, whole=False):
    """A function's instructions as a regular expression on the program's bytes, its operands that name the program
    left out, from its first instruction on while they follow one another; and the bytes it keeps. With 'whole',
    every instruction's own: [(place, length, pattern)]"""
    pattern, known, end = [], 0, None
    pieces = []
    for place in places:
        if end is not None and place != end and not whole:
            break
        instruction = analysis.instructions[place]
        raw = image[place:place + instruction.length]
        keep = cpu.kept(instruction)
        piece = b"".join(re.escape(bytes([byte])) if kept else b"." for byte, kept in zip(raw, keep))
        pattern.append(piece)
        pieces.append((place, instruction.length, re.compile(piece, re.DOTALL)))
        known += sum(keep)
        end = place + instruction.length
    if whole:
        return pieces, known
    return re.compile(b"".join(pattern), re.DOTALL), known


class Match:
    """The base's places matched to a version's: code (instructions) and data"""

    def __init__(self, cpu, base_image, base_symbols, version_image, version_symbols):
        self.cpu = cpu
        self.base_image, self.version_image = base_image, version_image
        print("analysing the base ...", flush=True)
        self.base = cpu.analyse(base_image, base_symbols)
        print("analysing the version ...", flush=True)
        self.version = cpu.analyse(version_image, version_symbols)
        self.code = {}              # {base instruction place: version instruction place}
        self.data = {}              # {base data place: version data place}
        self.how = Counter()

    def run(self):
        self.slots()
        self.sure_functions()
        self.align()
        self.function_pairs()
        self.within_functions()
        self.lone_functions()
        self.between_neighbours()
        for _ in range(3):
            self.by_targets()
            self.gaps()
            self.between_neighbours()
        self.by_targets()
        self.check_slots()
        self.named_data()
        return self

    def slots(self):
        """The rows of the banks' jump tables (the CPU's slot_rows: code calls a routine by its slot's address) in both
        at the same place: the same slot, whatever its row jumps to in each (a version redirects a slot to a routine of
        its own, and puts new ones in the spare slots or after the last: matched by their shape, they slid down the
        table onto them)"""
        self.sure = set()
        rows = getattr(self.cpu, "slot_rows", None)
        if rows is None:
            return
        for place in sorted(rows(self.base_image) & rows(self.version_image)):
            if place in self.base.instructions:
                self.code[place] = place
                self.sure.add(place)
        self.how["rows of the banks' jump tables, at their slots"] = len(self.sure)

    def check_slots(self):
        """A row of a bank's jump table stays at its slot if the version's row there jumps to code that starts as its
        target's does; if not, it goes to the version's row, of any bank's table, whose target starts so, if one only
        does (a version that moves a routine to another slot or bank: the 2 players Japan version's kid in sunglasses,
        bank 1B's 6021 in the World version, bank 14's 607E there, its code the same, and the car doors' code
        rewritten in its old place); if none does, it stays at its slot (redirected there to a routine of the
        version's own), unless the version's slot is empty"""
        rows = getattr(self.cpu, "slot_rows", None)
        if rows is None:
            return
        version_rows = rows(self.version_image)
        version_targets = {row: self.cpu.target_place(row, self.version_instruction(row)) for row in version_rows}

        def alike(mine, theirs, most=32):
            """How many instructions, one after the other in memory (past jumps and returns: a routine's next stretch
            is laid out after it), the code at a base place and at a version place start with alike (their operands
            that name the program aside), up to 'most'"""
            if theirs is None:
                return 0
            for count in range(most):
                instruction = self.base.instructions.get(mine) or self.cpu.decode(self.base, mine)
                other = self.version_instruction(theirs)
                if instruction is None or other is None or self.cpu.shape(instruction) != self.cpu.shape(other):
                    return count
                mine += instruction.length
                theirs += other.length
            return most

        # (each row's pair decided first and then given: two routines that swap their slots are both moved; a row whose
        # slot jumps to code alike keeps it, and no other row moves onto it)
        decided = {}
        kept = set()
        for row in sorted(rows(self.base_image) & version_rows):
            if self.code.get(row) != row:
                continue
            target = self.cpu.target_place(row, self.base.instructions[row])
            if target is None:
                continue
            here = alike(target, version_targets[row])
            scores = {other: alike(target, place) for other, place in version_targets.items() if other != row}
            best = max(scores.values(), default=0)
            if here >= SLOT_ALIKE and here >= best:
                kept.add(row)
                continue
            theirs = [other for other, score in scores.items() if score == best]
            if best >= SLOT_ALIKE and len(theirs) == 1:
                decided[row] = theirs[0]
            elif version_targets[row] is None:
                decided[row] = None
        kept |= {row for row in rows(self.base_image) & version_rows if self.code.get(row) == row} - set(decided)
        for row, place in list(decided.items()):
            if place in kept:
                if version_targets[row] is None:
                    decided[row] = None
                else:
                    del decided[row]
        followed = 0
        for row, place in decided.items():
            if place is None:
                del self.code[row]
                self.sure.discard(row)
                continue
            self.code[row] = place
            # (the routine the row jumps to moved with it, and what is laid out after it, as long as it is alike: a
            # moved object's code, its routines one after the other)
            mine = self.cpu.target_place(row, self.base.instructions[row])
            theirs = version_targets[place]
            for _ in range(MOVED_CODE_MOST):
                instruction = self.base.instructions.get(mine) or self.cpu.decode(self.base, mine)
                other = self.version_instruction(theirs)
                if instruction is None or other is None or self.cpu.shape(instruction) != self.cpu.shape(other):
                    break
                if mine in self.base.instructions and mine not in self.sure:
                    self.code[mine] = theirs
                    followed += 1
                mine += instruction.length
                theirs += other.length
        moved = sum(1 for place in decided.values() if place is not None)
        emptied = len(decided) - moved
        # (two rows of the base on one of the version: neither is sure)
        taken = Counter(place for row, place in self.code.items() if row in version_rows)
        for row in [row for row, place in self.code.items() if row in version_rows and taken[place] > 1]:
            del self.code[row]
            self.sure.discard(row)
        self.how["rows of the banks' jump tables moved to the slot that jumps where theirs went"] = moved
        self.how["rows of the banks' jump tables whose slot the version empties"] = emptied
        self.how["instructions of the routines those rows moved with"] = followed
        self.slotted = {row for row in rows(self.base_image) if row in self.code}

    def sure_functions(self):
        """A base function whose instructions, its operands that name the program aside, are in the version once and
        only once, from its start, its later runs at the same distance: the same function, sure"""
        slots = len(self.sure)
        taken = set(self.code.values())
        for entry, places in self.function_places(self.base).items():
            if not places or entry not in self.base.instructions:
                continue
            pattern, known = masked_pattern(self.cpu, self.base_image, self.base, places)
            if known < SURE_KNOWN:
                continue
            hits = [found.start() for found in pattern.finditer(self.version_image)]
            if len(hits) != 1:
                continue
            delta = hits[0] - entry
            rest, _ = masked_pattern(self.cpu, self.base_image, self.base, places, whole=True)
            if not all(piece.fullmatch(self.version_image[start + delta:start + delta + length])
                       for start, length, piece in rest):
                continue
            if any(place + delta in taken for place in places):
                continue
            for place in places:
                self.code[place] = place + delta
                self.sure.add(place)
                taken.add(place + delta)
        self.how["instructions of functions found whole once, sure"] = len(self.sure) - slots

    def base_key(self, place):
        """A base instruction's kind, and the version place its target went to (None if not known yet)"""
        instruction = self.base.instructions[place]
        target = self.cpu.target_place(place, instruction)
        return self.cpu.kind(instruction), None if target is None else self.code.get(target, -1)

    def version_key(self, place):
        """A version instruction's kind, and its target"""
        instruction = self.version_instruction(place)
        target = self.cpu.target_place(place, instruction)
        return self.cpu.kind(instruction), target

    def gaps(self):
        """The base instructions left out between two paired ones, and the version's left out between their pairs,
        paired by their kinds in order: what changed in a routine is bounded by what did not"""
        places = sorted(self.base.instructions)
        version_places = sorted(self.version.instructions)
        taken = set(self.code.values())
        paired = 0
        index = 0
        while index < len(places):
            if places[index] in self.code:
                index += 1
                continue
            end = index
            while end < len(places) and places[end] not in self.code:
                end += 1
            if index == 0 or end == len(places):
                index = end
                continue
            before, after = places[index - 1], places[end]
            low, high = self.code[before], self.code[after]
            mine = places[index:end]
            index = end
            if self.cpu.area_of(before) != self.cpu.area_of(after) or self.cpu.area_of(low) != self.cpu.area_of(high) or not low < high:
                continue
            theirs = [place for place in version_places[bisect_left(version_places, low + 1):
                                                         bisect_left(version_places, high)] if place not in taken]
            if not theirs or max(len(mine), len(theirs)) > GAP_MOST:
                continue
            matcher = SequenceMatcher(None, [self.base_key(place) for place in mine],
                                      [self.version_key(place) for place in theirs], autojunk=False)
            for block in matcher.get_matching_blocks():
                for offset in range(block.size):
                    self.code[mine[block.a + offset]] = theirs[block.b + offset]
                    taken.add(theirs[block.b + offset])
                    paired += 1
        self.how["instructions paired between two paired ones, by their kinds"] += paired

    def between_neighbours(self):
        """A base instruction left out between two that moved by the same distance, whose bytes are at that distance in
        the version, its operands that name the program aside: code nothing reaches (an unused routine, an empty
        vector), which the version's analysis has no instructions for until its symbols name them"""
        places = sorted(self.base.instructions)
        before = [None] * len(places)
        last = None
        for index, place in enumerate(places):
            if place in self.code:
                last = (self.cpu.area_of(place), self.code[place] - place)
            before[index] = last
        after = None
        moved = 0
        for index in range(len(places) - 1, -1, -1):
            place = places[index]
            if place in self.code:
                after = (self.cpu.area_of(place), self.code[place] - place)
                continue
            if after is None or before[index] != after or after[0] != self.cpu.area_of(place):
                continue
            delta = after[1]
            pattern, _ = masked_pattern(self.cpu, self.base_image, self.base, [place])
            length = self.base.instructions[place].length
            if pattern.fullmatch(self.version_image[place + delta:place + delta + length]):
                self.code[place] = place + delta
                moved += 1
        self.how["instructions between two that moved alike, the same bytes"] += moved

    def version_instruction(self, place):
        """The version's instruction at a place, decoded there if its analysis has none (code it does not reach)"""
        instruction = self.version.instructions.get(place)
        return instruction if instruction is not None else self.cpu.decode(self.version, place)

    def neighbour_deltas(self, place, mapped):
        """How far the paired base instructions just before and after a place moved, in its area"""
        index = bisect_left(mapped, place)
        deltas = []
        for neighbour in mapped[max(0, index - 1):index + 1]:
            if neighbour != place and self.cpu.area_of(neighbour) == self.cpu.area_of(place) and neighbour in self.code:
                deltas.append(self.code[neighbour] - neighbour)
        return deltas

    def by_targets(self):
        """A branch, jump or call goes where its pair goes. Where the pairs that go to a base place go in the version,
        most of them, is that place's pair; a pair that goes elsewhere is no pair; and an instruction with a target is
        the version's one instruction of its kind that goes where its target went (a table of jumps, LBRA after LBRA,
        is all of one shape: its entries are told apart by where they go)"""
        votes = defaultdict(Counter)
        for place, paired in self.code.items():
            target = self.cpu.target_place(place, self.base.instructions[place])
            theirs = self.cpu.target_place(paired, self.version_instruction(paired))
            if target is not None and theirs is not None and target in self.base.instructions:
                votes[target][theirs] += 1
        moved = 0
        images = set(self.code.values())
        for target, counter in votes.items():
            ranked = counter.most_common(2)
            best = ranked[0][0]
            if len(ranked) > 1 and ranked[1][1] == ranked[0][1]:
                continue            # (as many go one way as another: no evidence)
            if target not in self.code and best not in images:
                self.code[target] = best
                images.add(best)
                moved += 1
        self.how["places paired by where the pairs going to them go"] += moved
        by_target = defaultdict(list)
        for place, instruction in self.version.instructions.items():
            target = self.cpu.target_place(place, instruction)
            if target is not None:
                by_target[(instruction.mnemonic, target)].append(place)
        taken = Counter(self.code.values())
        mapped = sorted(self.code)
        undone = fixed = 0
        for place, instruction in self.base.instructions.items():
            target = self.cpu.target_place(place, instruction)
            if target is None or target not in self.code:
                continue
            wanted = self.code[target]
            paired = self.code.get(place)
            if paired is not None and (self.cpu.target_place(paired, self.version_instruction(paired)) == wanted
                                       or place in self.sure):
                continue
            if paired is not None:
                del self.code[place]
                taken[paired] -= 1
                undone += 1
            candidates = [other for other in by_target.get((instruction.mnemonic, wanted), ()) if not taken[other]]
            if len(candidates) != 1:
                # (code the version's analysis does not reach: an unused vector to a used routine) where the paired
                # instructions on either side say it went
                candidates = []
                for delta in self.neighbour_deltas(place, mapped):
                    other = place + delta
                    if not taken[other] and self.cpu.area_of(other) == self.cpu.area_of(place):
                        theirs = self.version_instruction(other)
                        if theirs.mnemonic == instruction.mnemonic and self.cpu.target_place(other, theirs) == wanted:
                            candidates = [other]
                            break
            if len(candidates) == 1:
                self.code[place] = candidates[0]
                taken[candidates[0]] += 1
                fixed += 1
        self.how["pairs undone: their targets were not each other's"] += undone
        self.how["instructions paired by where they go"] += fixed

    def function_pairs(self):
        """Each base function and the version function most of its instructions in runs went to, one each: the same
        function, changed or not (a function whose entry no run reached is a changed one: self.changed)"""
        theirs_of = {}
        for entry, places in self.function_places(self.version).items():
            for place in places:
                theirs_of[place] = entry
        candidates = []
        for entry, places in self.function_places(self.base).items():
            votes = Counter(theirs_of.get(self.code[place]) for place in places if place in self.code)
            votes.pop(None, None)
            if votes:
                ranked = votes.most_common(2)
                target, count = ranked[0]
                if len(ranked) > 1 and ranked[1][1] == count:
                    continue        # (as many went to one function as to another)
                if count * PAIR_SHARE >= len(places):
                    candidates.append((-count, entry, target))
        self.pairs, self.changed, taken = {}, {}, set()
        for _, entry, target in sorted(candidates):
            if target in taken:
                continue
            taken.add(target)
            self.pairs[entry] = target
            if entry not in self.code:
                self.changed[entry] = target
        self.how["functions changed at their start, by most of their instructions"] = len(self.changed)

    def within_functions(self):
        """In each pair of functions, the instructions no run took paired by their kinds: the same instruction with
        another number (a count, a coordinate), in the same order"""
        base_places = self.function_places(self.base)
        version_places = self.function_places(self.version)
        taken = set(self.code.values())
        for entry, target in self.pairs.items():
            mine, theirs = base_places[entry], version_places[target]
            matcher = SequenceMatcher(None, [self.base_key(place) for place in mine],
                                      [self.version_key(place) for place in theirs], autojunk=False)
            for block in matcher.get_matching_blocks():
                for offset in range(block.size):
                    place, other = mine[block.a + offset], theirs[block.b + offset]
                    if place not in self.code and other not in taken:
                        self.code[place] = other
                        taken.add(other)
                        self.how["instructions paired within their functions, other numbers"] += 1

    def align(self):
        """The instructions of each area paired by their shapes"""
        by_area = defaultdict(lambda: ([], []))
        for place in sorted(self.base.instructions):
            by_area[self.cpu.area_of(place)][0].append(place)
        for place in sorted(self.version.instructions):
            by_area[self.cpu.area_of(place)][1].append(place)
        for area, (mine, theirs) in sorted(by_area.items(), key=lambda item: str(item[0])):
            shapes_mine = [self.cpu.shape(self.base.instructions[place]) for place in mine]
            shapes_theirs = [self.cpu.shape(self.version.instructions[place]) for place in theirs]
            matcher = SequenceMatcher(None, shapes_mine, shapes_theirs, autojunk=False)
            blocks = [block for block in matcher.get_matching_blocks() if block.size >= RUN]
            taken = set(self.code.values())
            for block in blocks:
                for offset in range(block.size):
                    place, other = mine[block.a + offset], theirs[block.b + offset]
                    if place not in self.code and other not in taken:
                        self.code[place] = other
                        taken.add(other)
                        self.how["instructions in runs"] += 1

    def function_places(self, analysis):
        """{function entry: its instructions' places}, up to the next function's entry"""
        entries = sorted(self.cpu.functions(analysis))
        places = sorted(analysis.instructions)
        result = {}
        for number, entry in enumerate(entries):
            stop = entries[number + 1] if number + 1 < len(entries) else 1 << 24
            start = bisect_left(places, entry)
            end = bisect_left(places, stop)
            result[entry] = places[start:end]
        return result

    def lone_functions(self):
        """A base function no run reached, looked for by its bytes in the whole version, at an instruction there"""
        taken = set(self.code.values())
        for entry, places in self.function_places(self.base).items():
            if entry in self.code or entry not in self.base.instructions:
                continue
            pattern, known = masked_pattern(self.cpu, self.base_image, self.base, places)
            if known < LONE_KNOWN:
                continue
            hits = [match.start() for match in pattern.finditer(self.version_image)
                    if match.start() in self.version.instructions and match.start() not in taken]
            if len(hits) != 1:
                continue
            delta = hits[0] - entry
            pieces, _ = masked_pattern(self.cpu, self.base_image, self.base, places, whole=True)
            moved = [place for place, length, piece in pieces
                     if place not in self.code and place + delta not in taken
                     and piece.fullmatch(self.version_image[place + delta:place + delta + length])]
            for place in moved:
                self.code[place] = place + delta
                taken.add(place + delta)
            self.how["instructions of functions found alone"] += len(moved)

    def named_data(self):
        """The data each pair of instructions names, paired: the base's names at an address, the version's at its own"""
        votes = defaultdict(Counter)
        for mine, theirs in self.code.items():
            names_mine = self.base.named_by.get(mine)
            names_theirs = self.version.named_by.get(theirs)
            if not names_mine:
                continue
            values_mine = [self.cpu.operand_value(operand) for operand in self.base.instructions[mine].operands
                           if self.cpu.names_program(self.base.instructions[mine], operand)]
            version_instruction = self.version_instruction(theirs)
            values_theirs = [self.cpu.operand_value(operand) for operand in version_instruction.operands
                             if self.cpu.names_program(version_instruction, operand)]
            for value_mine, value_theirs in zip(values_mine, values_theirs):
                for place in names_mine:
                    if self.cpu.cpu_of(place) != value_mine:
                        continue
                    # (data in its code's own bank is in the bank its pair is in: a routine moved to another bank with
                    # its tables, as the 2 players Japan version's rabbit; other data stays in its bank)
                    bank = self.cpu.bank_of(place)
                    if bank is not None and bank == self.cpu.bank_of(mine):
                        bank = self.cpu.bank_of(theirs)
                    # (the version's analysis may not walk that code: unused, reached by what it does not follow)
                    for other in names_theirs or (self.cpu.place_from(bank, value_theirs),):
                        if other is not None and self.cpu.cpu_of(other) == value_theirs                                 and self.cpu.bank_of(other) == bank:
                            votes[place][other] += 1
        for place, counter in votes.items():
            self.data[place] = counter.most_common(1)[0][0]
        self.how["places of data named by paired instructions"] = len(self.data)

    def place_of(self, place, is_code):
        """Where a base place is in the version, or None"""
        if is_code:
            return self.code.get(place, self.changed.get(place))
        if place in self.data:
            return self.data[place]
        return self.code.get(place)

    def near_bytes(self, place, length):
        """A place of data no instruction pair names, looked for by its bytes near where the places around it moved"""
        moved = sorted((mine, theirs) for mine, theirs in list(self.code.items()) + list(self.data.items())
                       if self.cpu.area_of(mine) == self.cpu.area_of(place))
        if not moved:
            return None
        index = bisect_left(moved, (place, -1))
        neighbours = moved[max(0, index - 1):index + 1]
        expected = place + min((theirs - mine for mine, theirs in neighbours), key=abs)
        needle = self.base_image[place:place + length]
        low = max(0, expected - NEAR)
        best = None
        for match in re.finditer(re.escape(needle), self.version_image[low:expected + NEAR + length]):
            found = low + match.start()
            if self.cpu.area_of(found) == self.cpu.area_of(place) and (best is None or abs(found - expected) < abs(best - expected)):
                best = found
        return best


BY_FUNCTION = ("comment", "param", "result", "flag", "constant", "window", "task", "unread")


def translate(cpu, text, places):
    """Each place of the text the version has moved to its own"""
    def moved(match):
        place = int(match.group(0), 16)
        return cpu.place_text(places[place]) if cpu.is_place(place) and place in places else match.group(0)
    return cpu.TOKEN.sub(moved, text)


def rewrite_symbols(cpu, lines, places, gone, entries=None, structs=(), data=()):
    """symbols.txt's lines carried to the version: (its lines, the ones that could not be). 'places' maps the base's
    places to the version's, 'gone' names the functions the version does not have; 'entries' gives a function's name
    its base entry, so that a local's sites stay about as far from its function's start as they were; 'structs' names
    the structures the version gives its own shape (their struct and field lines are not carried), 'data' the named
    data it gives its own lines for (their place lines are not carried). A line that
    cannot be carried is kept as a comment ('#? ' and the line), and so is a code line whose table of targets was not
    carried"""
    out, review = [], []
    entries = entries or {}
    tables_gone = {words[2].split("[")[0] for words in (line.split() for line in lines)
                   if len(words) > 2 and cpu.TOKEN.fullmatch(words[0]) and words[1] in cpu.DATA_KINDS
                   and int(words[0], 16) not in places}

    paired = sorted(places)

    def moved_like_the_one_before(site):
        # (the paired instruction just before the site moved by as much: the site is in code the version kept as it
        # was, wherever its function's entry went; find_nearest_player's is a LBRA of the fixed program's jump table)
        before = bisect_left(paired, site) - 1
        if before < 0:
            return False
        neighbour = paired[before]
        return cpu.area_of(neighbour) == cpu.area_of(site) and places[site] - site == places[neighbour] - neighbour

    def near_its_start(function, where):
        if function not in entries or entries[function] not in places:
            return True
        start = entries[function]
        return all(cpu.area_of(int(part, 16)) == cpu.area_of(start) and cpu.area_of(places[int(part, 16)]) == cpu.area_of(places[start])
                   and abs((places[int(part, 16)] - places[start]) - (int(part, 16) - start)) <= LOCAL_SLACK
                   or moved_like_the_one_before(int(part, 16))
                   for part in where)

    def drop(line):
        out.append("#? " + line)
        review.append(line)

    for line in lines:
        words = line.split()
        if not words or words[0].startswith("#"):
            out.append(translate(cpu, line, places))
        elif cpu.TOKEN.fullmatch(words[0]) and len(words) >= 2 and words[1] in cpu.CODE_KINDS + cpu.DATA_KINDS:
            calls = [word.split("=", 1)[1] for word in words[3:] if word.startswith("calls=")]
            if words[1] in cpu.DATA_KINDS and len(words) > 2 and words[2].split("[")[0] in data:
                drop(line)
            elif int(words[0], 16) in places and not any(table in tables_gone for table in calls):
                out.append(translate(cpu, line, places))
            else:
                drop(line)
        elif cpu.FOUR.fullmatch(words[0]):
            out.append(line)
        elif words[0] == "local" and len(words) >= 3:
            where = words[2].split(",")
            # (a site 'entry' is the function's entry, wherever it went: it stays as it is)
            sites = [part for part in where if part != "entry"]
            if words[1] in gone or not all(cpu.TOKEN.fullmatch(part) and int(part, 16) in places for part in sites) \
                    or not near_its_start(words[1], sites):
                drop(line)
                continue
            start = line.index(words[2], line.index(words[1]) + len(words[1]))
            moved = ",".join(part if part == "entry" else cpu.place_text(places[int(part, 16)]) for part in where)
            out.append(line[:start] + moved + line[start + len(words[2]):])
        elif words[0] in BY_FUNCTION and len(words) >= 2 and words[1] in gone:
            drop(line)
        elif words[0] == "scoped" and len(words) >= 3 and words[2] in gone:
            # (a function's own name for a field of its family: scoped FAMILY FUNCTION OFFSET NAME TYPE)
            drop(line)
        elif words[0] in ("struct", "field") and len(words) >= 2 and words[1] in structs:
            drop(line)
        elif words[0] == "comment":
            out.append(translate(cpu, line, places))
        else:
            out.append(line)
    return out, review


def carry(match, symbols_lines):
    """The places symbols.txt names, the version's: {base place: version place}, the base functions the version has
    not, and the review's lines about the data looked for by its bytes"""
    cpu = match.cpu
    places = {}
    named = []
    for line in symbols_lines:
        words = line.split()
        if len(words) >= 2 and cpu.TOKEN.fullmatch(words[0]) and words[1] in cpu.CODE_KINDS + cpu.DATA_KINDS:
            named.append((int(words[0], 16), words[1], words[2] if len(words) > 2 else ""))
    starts = sorted(place for place, _, _ in named)
    # where the base functions' first instructions went
    entry_places = {match.code[place] for place, line_kind, _ in named if line_kind == "func" and place in match.code}
    base_functions = match.function_places(match.base)
    version_places = sorted(match.version.instructions)
    paired = set(match.code.values())

    def moved_entry(entry):
        """Where a base function whose first instructions have no pair starts in the version: the start of the
        stretch of unpaired instructions (MOVED_ENTRY_MOST at most) right before its first paired instruction's
        place, when nothing falls through into that stretch (the version put its own code in place of the base's
        first instructions: a call to a routine the version shares among several)"""
        function = base_functions.get(entry, [])
        first = next((place for place in function if place in match.code), None)
        # (most of the function paired, and only its first few instructions not)
        if first is None or 2 * sum(1 for place in function if place in match.code) < len(function) \
                or function.index(first) > MOVED_ENTRY_MOST:
            return None
        index = bisect_left(version_places, match.code[first])
        start = None
        while index > 0 and match.code[first] - version_places[index - 1] <= 3 * MOVED_ENTRY_MOST:
            previous = version_places[index - 1]
            if previous in paired or previous + match.version.instructions[previous].length != version_places[index] \
                    or cpu.area_of(previous) != cpu.area_of(match.code[first]):
                break
            start, index = previous, index - 1
        if start is None or len([place for place in version_places[index:] if place < match.code[first]]) \
                > MOVED_ENTRY_MOST:
            return None
        if index > 0:
            before = version_places[index - 1]
            instruction = match.version.instructions[before]
            if before + instruction.length == start and instruction.flow not in (cpu.FLOW_JUMP, cpu.FLOW_RETURN):
                return None
        return start

    owner = {place: entry for entry, function in base_functions.items() for place in function}
    base_of = {theirs: mine for mine, theirs in match.code.items()}
    moved = {place: moved_entry(place) for place, line_kind, _ in named if line_kind == "func" and place not in match.code}

    def its_own(entry, target):
        """Whether the version function a base function was paired with can take its name: no other base
        function's first instruction went there or starts there (moved_entry), and its first instruction is new or the
        base function's own"""
        return target not in entry_places and all(other == entry or found != target for other, found in moved.items()) \
            and (target not in base_of or owner.get(base_of[target]) == entry)

    gone = set()
    for place, line_kind, name in named:
        # a function whose start changed goes to the function it was paired with, not where its first instruction
        # went (a base function split in two in the version: the name to the part the base's callers reach, the
        # rest the version's own), unless another base function's first instruction went there (the version's
        # function holds code that table jumps reach, its stretches the base's functions); a function whose first
        # instructions have no pair, to where its stretch starts in the version
        found = None
        # (a row of a bank's jump table: where its slot went, Match.check_slots, whatever the code it jumps to)
        if line_kind == "func" and place in getattr(match, "slotted", ()):
            found = match.code[place]
        if found is None and line_kind == "func" and place in match.changed                 and its_own(place, match.changed[place]):
            found = match.changed[place]
        if found is None and line_kind == "func" and place not in match.code:
            found = moved.get(place)
            if found is not None:
                match.how["functions whose first instructions were put in place of"] += 1
        if found is None and not (line_kind == "func" and place not in match.code):
            found = match.place_of(place, line_kind in cpu.CODE_KINDS)
        if found is None and line_kind in cpu.DATA_KINDS:
            index = bisect_left(starts, place + 1)
            following = starts[index] if index < len(starts) else place + 32
            found = match.near_bytes(place, max(4, min(32, following - place)))
            if found is not None:
                match.how["places of data found by their bytes"] += 1
        if found is None:
            if line_kind == "func":
                gone.add(name)
            continue
        places[place] = found
    # the instructions too, for the locals' sites and the places comments cite
    for mine, theirs in match.code.items():
        places.setdefault(mine, theirs)
    for mine, theirs in match.data.items():
        places.setdefault(mine, theirs)
    return places, gone


def check_own_places(set_name, places, prefix="", source=None):
    """The places of the program the version's own settings name (the game's profile: PREFIXversion_places over its
    values and the version's, own_values) have to be where the base's (or the source version's) went: stops with the
    ones that are not"""
    places_of = getattr(game_profile, f"{prefix}version_places", None)
    if places_of is None:
        return
    base_values = {**vars(game_profile), **(game_profile.own_values(source) if source else {})}
    own = game_profile.own_values(set_name)
    mine = places_of(base_values)
    theirs = places_of({**base_values, **own})
    wrong = [f"  {what} {place:06X}: the {source or 'base'}'s {base:06X} is "
             + (f"at {places[base]:06X}" if base in places else "nowhere in the version")
             for (what, base), (_, place) in zip(mine, theirs) if places.get(base) != place]
    if len(mine) != len(theirs):
        wrong.append(f"  {len(theirs)} places in the version's settings, {len(mine)} in the base's")
    if wrong:
        raise SystemExit(f"versions/{set_name}/profile.py: places that are not where the {source or 'base'}'s went\n"
                         + "\n".join(wrong))
    if own and theirs:
        print(f"versions/{set_name}/profile.py: its {len(theirs)} {prefix}places are where the {source or 'base'}'s went")


def carry_program(cpu, set_name, base_image, version_image, name, out, source=None):
    """Carries the base's symbols file 'name' (symbols.txt, sound_symbols.txt) to the version: out/name,
    out/PREFIXreview.txt, out/PREFIXplaces.txt, out/own_NAME and, for a CPU with CODE_TABLE_KINDS, out/tables_NAME
    (PREFIX: the name's before 'symbols.txt'); from the source version's (build/versions/SOURCE/name) if one is given"""
    prefix = name[:-len("symbols.txt")]
    own = ROOT / "versions" / set_name / name
    # the version's own lines; 'drop NAME' takes a base function the version has not, though its code may be
    # paired (a table's entry past its end that leads elsewhere in the version), with its lines out, or the base's
    # data of that name, which the version's own lines give another shape (a table of more entries); 'drop struct
    # NAME' a structure the version gives its own shape (its own struct and field lines)
    own_lines = own.read_text(encoding="utf-8").splitlines() if own.exists() else []
    dropped = {line.split()[1] for line in own_lines if len(line.split()) == 2 and line.split()[0] == "drop"}
    own_structs = {line.split()[2] for line in own_lines
                   if len(line.split()) == 3 and line.split()[:2] == ["drop", "struct"]}
    own_lines = [line for line in own_lines if not (line.split()[:1] == ["drop"] and len(line.split()) in (2, 3))]
    own_path = out / f"own_{name}"
    own_path.write_text("\n".join(own_lines) + "\n", encoding="utf-8")

    base_path = ROOT / "build" / "versions" / source / name if source else ROOT / name
    base_symbols = cpu.load_symbols(base_path)
    lines = base_path.read_text(encoding="utf-8").splitlines()
    # (a source version's file keeps the base's lines it could not be given as '#? ' comments: not its own)
    if source:
        lines = [line for line in lines if not line.startswith("#? ")]
    entries = {line.split()[2]: int(line.split()[0], 16) for line in lines
               if len(line.split()) > 2 and cpu.TOKEN.fullmatch(line.split()[0]) and line.split()[1] == "func"}
    data_names = {words[2].split("[")[0] for words in (line.split() for line in lines)
                  if len(words) > 2 and cpu.TOKEN.fullmatch(words[0]) and words[1] in cpu.DATA_KINDS}
    unknown = sorted(dropped - set(entries) - data_names)
    if unknown:
        raise SystemExit(f"versions/{set_name}/{name}: drop of no base function or data: {', '.join(unknown)}")
    unknown = sorted(own_structs - {line.split()[1] for line in lines if line.split()[:1] == ["struct"]})
    if unknown:
        raise SystemExit(f"versions/{set_name}/{name}: drop of no base structure: {', '.join(unknown)}")
    dropped_data = dropped - set(entries)
    dropped -= dropped_data

    def carried_by(version_symbols):
        match = Match(cpu, base_image, base_symbols, version_image, cpu.load_symbols(version_symbols)).run()
        places, gone = carry(match, lines)
        for function in dropped:
            places.pop(entries[function], None)
        gone |= dropped
        return (match, places, gone) + rewrite_symbols(cpu, lines, places, gone, entries, own_structs, dropped_data)

    match, places, gone, carried, review = carried_by(own_path)
    # (a CPU whose code a table of code reaches that its analysis does not follow without the table's line, the Z80:
    # the version's analysis with the tables the first match carried, which the version's own lines do not give at
    # their places, and the match again: code of one shape repeated, effect after effect, is told apart once the
    # version's analysis has it all, as the base's has; tables_NAME)
    table_kinds = getattr(cpu, "CODE_TABLE_KINDS", ())
    if table_kinds:
        own_tables = {line.split()[0] for line in own_lines if len(line.split()) > 1 and line.split()[1] in table_kinds}
        tables = [line for line in carried if len(line.split()) > 1 and line.split()[1] in table_kinds
                  and cpu.TOKEN.fullmatch(line.split()[0]) and line.split()[0] not in own_tables]
        tables_path = out / f"tables_{name}"
        tables_path.write_text("\n".join(own_lines + tables) + "\n", encoding="utf-8")
        match, places, gone, carried, review = carried_by(tables_path)
    check_own_places(set_name, places, prefix, source)

    header = [f"# {set_name}: generated by tools/match_version.py from {name} "
              f"({'build/versions/' + source + '/' + name if source else 'the base set' + chr(39) + 's'}) and "
              f"versions/{set_name}/{name}; lines '#? ' are the base's the version could not be given"]
    # (an own line the carry gives as well, word for word, once: a base function the version's own lines place, its
    # code reached by what the version's analysis does not follow without it, and found there by the match)
    given = {tuple(line.split()) for line in carried if line.split() and not line.startswith("#")}
    own_out = [line for line in own_lines if line.startswith("#") or tuple(line.split()) not in given]
    # (and an own comment of a function in place of the carried one: what the version's code does)
    own_comments = {line.split()[1] for line in own_out if line.split()[:1] == ["comment"] and len(line.split()) > 1}
    carried = [line for line in carried
               if not (line.split()[:1] == ["comment"] and len(line.split()) > 1 and line.split()[1] in own_comments)]
    (out / name).write_text("\n".join(header + carried + own_out) + "\n", encoding="utf-8")

    # the version's functions no base function's name went to: its own code, to be named
    reached = {places[place] for place in entries.values() if place in places}
    reached |= {int(line.split()[0], 16) for line in own_lines
                if len(line.split()) >= 3 and cpu.TOKEN.fullmatch(line.split()[0]) and line.split()[1] == "func"}
    new_functions = sorted(entry for entry in cpu.functions(match.version) if entry not in reached)
    base_names = {int(line.split()[0], 16): line.split()[2] for line in lines
                  if len(line.split()) > 2 and cpu.TOKEN.fullmatch(line.split()[0]) and line.split()[1] == "func"}
    changed = [f"{cpu.place_text(entry)} -> {cpu.place_text(target)} {base_names.get(entry, '')}"
               for entry, target in sorted(match.changed.items()) if base_names.get(entry) not in dropped]
    report = [f"{set_name}: {len(match.code)} of {len(match.base.instructions)} base instructions matched "
              f"({len(match.version.instructions)} in the version)"]
    report += [f"  {what}: {count}" for what, count in match.how.items()]
    report.append(f"base functions the version has not (by their entries): {len(gone)}")
    report.append(f"version functions no base function's name went to: {len(new_functions)}")
    report.append(f"{name} lines not carried: {len(review)}")
    (out / f"{prefix}review.txt").write_text("\n".join(
        report + ["", "== functions changed at their start (their names, comments and parameters to check)"]
        + changed + ["", "== lines not carried"] + review + ["", "== version functions no base function's name went to"]
        + [cpu.place_text(entry) for entry in new_functions]) + "\n", encoding="utf-8")
    names = {place: line_name for place, line_name in ((int(line.split()[0], 16), line.split()[2]) for line in lines
             if len(line.split()) > 2 and cpu.TOKEN.fullmatch(line.split()[0])
             and line.split()[1] in cpu.CODE_KINDS + cpu.DATA_KINDS)}
    (out / f"{prefix}places.txt").write_text("\n".join(
        f"{cpu.place_text(place)} {cpu.place_text(places[place])} {line_name}"
        for place, line_name in sorted(names.items()) if place in places) + "\n", encoding="utf-8")
    print("\n".join(report))
    print(f"wrote {out / name}, {prefix}review.txt, {prefix}places.txt")


def main():
    if getattr(game_profile, "VERSION", False):
        raise SystemExit("match_version carries the base's symbols to a version: it runs without --set")
    arguments = sys.argv[1:]
    options = {}
    for option in ("--base", "--from", "--out"):
        if option in arguments:
            position = arguments.index(option)
            options[option] = arguments[position + 1]
            del arguments[position:position + 2]
    if len(arguments) != 1:
        raise SystemExit(__doc__)
    found = rom.load_set(Path(arguments[0]))
    set_name = rom.set_of(found) if hasattr(rom, "set_of") else Path(arguments[0]).stem
    source = options.get("--from")
    if source is not None and (source not in getattr(rom, "SETS", {}) or source == rom.SET_NAME):
        raise SystemExit(f"--from takes another version: {', '.join(set(getattr(rom, 'SETS', {})) - {rom.SET_NAME})}")
    if source is not None and not (ROOT / "build" / "versions" / source).is_dir():
        raise SystemExit(f"--from {source}: run tools/match_version.py on its ROM first")
    default_base = ROOT / "rom" / f"{source}.zip" if source else ROOT / "rom"
    base = rom.load_set(Path(options.get("--base", default_base)))
    out = Path(options.get("--out", ROOT / "build" / "versions" / set_name))
    out.mkdir(parents=True, exist_ok=True)
    for module, name, builder in PROGRAMS:
        cpu = importlib.import_module(module).CPU
        carry_program(cpu, set_name, getattr(rom, builder)(base), getattr(rom, builder)(found), name, out, source)


if __name__ == "__main__":
    main()
