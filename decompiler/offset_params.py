"""memory.STATE_OFFSET_PARAMETERS: a function's parameter that is an offset into a record of the state's, which every
caller gives as a constant and the function reads and writes only the value at (step 9, r9c). OutRunners'
test_mode_coin_assignments_step_value: the coin setting to step (10 coins_per_credit, 11 first_chute_multiplier, into
the EEPROM's contents), AT8(game->eeprom, setting_offset). The function takes a pointer to the value instead
(uint8_t *setting, setting[0]), each caller the member's address (&game->eeprom.settings.coins_per_credit), its
prototype in game.h too.

An entry function -> (parameter, record, name). Each stops the decompile: a function the program does not have, a
parameter it does not take as a uint32_t, a record that is no member of struct game, a use of the parameter other than
ATw(game->RECORD, PARAMETER) of one width w, no caller, a caller that passes no constant (a local set once to one and
used nowhere else, or the constant itself), an offset where no member of that width starts."""
import re

from . import memory

SIZES = {"uint8_t": 1, "int8_t": 1, "uint16_t": 2, "int16_t": 2, "uint32_t": 4, "int32_t": 4}


def apply(texts, names, game_h_path, ram_h):
    """Each entry of the option rewritten in the functions' texts (by entry) and in game.h."""
    by_name = {names.get(entry, hex(entry)): entry for entry in texts}
    game_h = game_h_path.read_text(encoding="ascii")
    for function, (parameter, record, name) in sorted(memory.STATE_OFFSET_PARAMETERS.items()):
        if function not in by_name:
            raise SystemExit(f"STATE_OFFSET_PARAMETERS: no function {function}")
        if not re.search(rf"^\tstruct \w+ {record};$", game_struct(ram_h), re.M):
            raise SystemExit(f"STATE_OFFSET_PARAMETERS: {function}: struct game has no record {record}")
        named = {key: texts[entry] for key, entry in by_name.items()}
        named, game_h = rewrite(named, game_h, ram_h, function, parameter, record, name)
        for key, text in named.items():
            texts[by_name[key]] = text
    game_h_path.write_text(game_h, encoding="ascii")


def game_struct(ram_h):
    found = re.search(r"^struct game\n\{\n(.*?)^\};$", ram_h, re.M | re.S)
    return found.group(1) if found else ""


def place_of(ram_h, struct, offset, size):
    blocks = {}
    for m in re.finditer(r"struct (\w+)\n\{\n(.*?)\n\};", ram_h, re.DOTALL):
        blocks[m.group(1)] = m.group(2)
    member_re = re.compile(
        r"\t(?:(uint8_t|int8_t|uint16_t|int16_t|uint32_t|int32_t)|struct (\w+))"
        r" (\w+)(?:\[(0x[0-9A-Fa-f]+)\])?;")
    sizes = {"uint8_t": 1, "int8_t": 1, "uint16_t": 2, "int16_t": 2,
             "uint32_t": 4, "int32_t": 4}

    def size_of(name):
        total = 0
        for m in member_re.finditer(blocks.get(name, "")):
            plain, nested = m.group(1), m.group(2)
            n = int(m.group(4), 16) if m.group(4) else 1
            total += n * (sizes[plain] if plain else size_of(nested))
        return total

    def find(name, off):
        if name not in blocks:
            return None
        pos = 0
        for m in member_re.finditer(blocks[name]):
            plain, nested, mname, count = m.group(1), m.group(2), m.group(3), m.group(4)
            n = int(count, 16) if count else 1
            esize = sizes[plain] if plain else size_of(nested)
            if pos <= off < pos + n * esize:
                idx = (off - pos) // esize
                inner = (off - pos) % esize
                head = mname + ("[0x%X]" % idx if count is not None else "")
                if plain:
                    if inner != 0 or esize != size or mname.startswith("pad_"):
                        return None
                    return head
                sub = find(nested, inner)
                return head + "." + sub if sub else None
            pos += n * esize
        return None

    return find(struct, offset)


def rewrite(texts, game_h, ram_h, function, parameter, record, name):
    def fail(reason):
        raise SystemExit(f"STATE_OFFSET_PARAMETERS: {function}: {reason}")

    if function not in texts:
        fail("no such function")
    lines = texts[function].split("\n")
    heads = [i for i, line in enumerate(lines) if re.match(r"\w[^(]*\b" + re.escape(function) + r"\(", line)]
    if not heads:
        fail("no uint32_t " + parameter + " in the signature")
    head = heads[0]    # (the function's comment comes before its signature)
    sig = lines[head]
    sm = re.search(r"uint32_t\s+" + re.escape(parameter) + r"\b", sig)
    if not sm:
        fail("no uint32_t " + parameter + " in the signature")
    ptext = sig[sig.find("(") + 1:sig.rfind(")")]
    names = []
    for p in ptext.split(","):
        pm = re.search(r"(\w+)$", p.strip())
        names.append(pm.group(1) if pm else "")
    if parameter not in names:
        fail("no uint32_t " + parameter + " in the signature")
    pos = names.index(parameter)

    body = "\n".join(lines[head + 1:])
    widths = set()

    def sub(m):
        widths.add(int(m.group(1)))
        return name + "[0]"

    body = re.sub(r"AT(8|16|32)\(\s*game\s*->\s*" + re.escape(record)
                  + r"\s*,\s*" + re.escape(parameter) + r"\s*\)", sub, body)
    if not widths or len(widths) != 1 or re.search(r"\b" + re.escape(parameter) + r"\b", body):
        fail(f"{parameter} is used other than as an offset into game->{record}")
    w = widths.pop()
    lines[head] = sig[:sm.start()] + "uint%d_t *%s" % (w, name) + sig[sm.end():]
    new_texts = dict(texts)
    new_texts[function] = "\n".join(lines[:head + 1]) + "\n" + body

    gh_lines = game_h.split("\n")
    hit = False
    for i, ln in enumerate(gh_lines):
        if re.search(r"\b" + re.escape(function) + r"\s*\(", ln) and \
           re.search(r"uint32_t\s+" + re.escape(parameter) + r"\b", ln):
            gh_lines[i] = re.sub(r"uint32_t\s+" + re.escape(parameter) + r"\b",
                                 "uint%d_t *%s" % (w, name), ln)
            hit = True
    if not hit:
        fail("game_h has no prototype of the function")
    new_game_h = "\n".join(gh_lines)

    callers = [f for f in texts if f != function
               and re.search(r"\b" + re.escape(function) + r"\s*\(", texts[f])]
    if not callers:
        fail("no function calls it")

    gm = re.search(r"struct game\n\{\n(.*?)\n\};", ram_h, re.DOTALL)
    smem = re.search(r"\tstruct (\w+) " + re.escape(record) + r";", gm.group(1) if gm else "")
    if not smem:
        fail("no struct member " + record + " in struct game")
    stype = smem.group(1)

    for caller in callers:
        clines = new_texts[caller].split("\n")
        for i, line in enumerate(clines):
            for cm in re.finditer(r"\b" + re.escape(function) + r"\(([^()]*)\)", line):
                args = cm.group(1).split(", ")
                if pos >= len(args):
                    fail("the offset passed is no constant")
                arg = args[pos]
                var = None
                if re.fullmatch(r"0x[0-9A-F]+u", arg):
                    off = int(arg[2:-1], 16)
                elif re.fullmatch(r"\w+", arg):
                    var = arg
                    sets = [j for j, ln in enumerate(clines) if re.fullmatch(r"\t+" + var + r" = 0x[0-9A-F]+u;", ln)]
                    uses = [j for j, ln in enumerate(clines) if re.search(r"\b" + var + r"\b", ln)]
                    declared = [j for j in uses if re.fullmatch(r"\tuint32_t (?:\w+ = 0, )*" + var + r" = 0(?:, \w+ = 0)*;", clines[j])]
                    if len(sets) != 1 or len(declared) != 1 or not declared[0] < sets[0] < i \
                            or sorted(uses) != sorted({declared[0], sets[0], i}):
                        fail("the offset passed is no constant")
                    off = int(re.search(r"0x([0-9A-F]+)u", clines[sets[0]]).group(1), 16)
                else:
                    fail("the offset passed is no constant")
                path = place_of(ram_h, stype, off, w // 8)
                if path is None:
                    fail("no member of struct %s at 0x%X of that size" % (stype, off))
                args[pos] = "&game->%s.%s" % (record, path)
                clines[i] = line = line[:cm.start(1)] + ", ".join(args) + line[cm.end(1):]
                if var is not None:
                    d, s = declared[0], sets[0]
                    items = [item for item in clines[d][len("\tuint32_t "):-1].split(", ") if item != var + " = 0"]
                    clines[s] = None
                    if items:
                        clines[d] = "\tuint32_t " + ", ".join(items) + ";"
                    else:
                        clines[d] = None
                        # (no declaration left at all: the blank line after them goes too)
                        brace = clines.index("{")    # (the body's first line: the comment and signature come before)
                        rest = [ln for ln in clines[brace + 1:d + 1] if ln is not None]
                        if not rest and d + 1 < len(clines) and clines[d + 1] == "":
                            clines[d + 1] = None
        new_texts[caller] = "\n".join(ln for ln in clines if ln is not None)

    return new_texts, new_game_h
