"""memory.STATE_WHOLE_RECORD_COPIES: a run of lines that copies every byte of a record from another record of its
structure, one assignment of the record (step 9, r9c). OutRunners' player_car_project_road: a segment of the road with
no projection of its own takes the one before's, its x and y through one 32-bit value, its scale and width one by one,
and its depth layer and its width code two at a time with the bytes after them (AS32, the second through a temporary):
the sixteen bytes of a struct projected_segment, which is *projected_segment = *previous_projected.

The forms of a run's lines, each of the same two pointers DST and SRC the function declares to one structure:
  DST->f = SRC->f;                      f's bytes
  AS32(DST->f) = AS32(SRC->f);          4 bytes from f's offset (AS16: 2)
  T = AS32(SRC->f); ... AS32(DST->f) = T;
  T = (SRC->a | ((uint32_t)SRC->b << 16u)); ... DST->a = (uint16_t)T; ... DST->b = (uint16_t)(T >> 16u);
A run that copies each byte of the structure once, from the same offset, becomes "*DST = *SRC;" and its temporaries,
read nowhere else, leave the declarations. A run that misses a byte or copies one twice is left as it is; a function of
the option with no such run, or a temporary read outside its run, stops the decompile."""
import re

SIZES = {"uint8_t": 1, "int8_t": 1, "uint16_t": 2, "int16_t": 2, "uint32_t": 4, "int32_t": 4}
done = set()    # (function names) a run was folded in: check_used


def stop(name, reason):
    raise SystemExit(f"STATE_WHOLE_RECORD_COPIES: {name}: {reason}")


def layout(ram_h, struct):
    """({member: (offset, size)}, size) of struct 'struct' in ram_h, or (None, 0) for one of no plain fields."""
    body = re.search(rf"^struct {struct}\n\{{\n(.*?)^\}};$", ram_h, re.M | re.S)
    if body is None:
        return None, 0
    fields, offset = {}, 0
    for line in body.group(1).splitlines():
        found = re.fullmatch(r"\t(\w+) (\w+)(?:\[0x([0-9A-F]+)\])?;", line)
        if found is None or found.group(1) not in SIZES:
            return None, 0
        size = SIZES[found.group(1)] * (int(found.group(3), 16) if found.group(3) else 1)
        fields[found.group(2)] = (offset, size)
        offset += size
    return fields, offset


def pointer_struct(text, variable):
    """The structure a pointer the function declares points to, or None."""
    found = re.search(rf"^\t(?:const )?struct (\w+) (?:[^;\n]*, )?\*{variable}\b", text, re.M)
    return found.group(1) if found else None


def line_bytes(line, dst, src, fields, temps):
    """The bytes (offset, size) a line of a run copies, the temporaries it sets or reads, or None for no such line."""
    d, s = re.escape(dst), re.escape(src)
    found = re.fullmatch(rf"\t+{d}->(\w+) = {s}->(\w+);", line)
    if found and found.group(1) == found.group(2) and found.group(1) in fields:
        return [fields[found.group(1)]], "copy"
    found = re.fullmatch(rf"\t+AS(16|32)\({d}->(\w+)\) = AS\1\({s}->(\w+)\);", line)
    if found and found.group(2) == found.group(3) and found.group(2) in fields:
        return [(fields[found.group(2)][0], int(found.group(1)) // 8)], "copy"
    found = re.fullmatch(rf"\t+(\w+) = AS(16|32)\({s}->(\w+)\);", line)
    if found and found.group(3) in fields:
        temps[found.group(1)] = ("wide", fields[found.group(3)][0], int(found.group(2)) // 8)
        return [], "temp"
    found = re.fullmatch(rf"\t+AS(16|32)\({d}->(\w+)\) = (\w+);", line)
    if found and temps.get(found.group(3), (None,))[0] == "wide" and found.group(2) in fields:
        _, offset, size = temps[found.group(3)]
        if offset != fields[found.group(2)][0] or size != int(found.group(1)) // 8:
            return None
        return [(offset, size)], "copy"
    found = re.fullmatch(rf"\t+(\w+) = \({s}->(\w+) \| \(\(uint32_t\){s}->(\w+) << 16u\)\);", line)
    if found and found.group(2) in fields and found.group(3) in fields \
            and fields[found.group(2)][1] == 2 and fields[found.group(3)] == (fields[found.group(2)][0] + 2, 2):
        temps[found.group(1)] = ("halves", found.group(2), found.group(3))
        return [], "temp"
    found = re.fullmatch(rf"\t+{d}->(\w+) = \(uint16_t\)(\w+);", line)
    if found and temps.get(found.group(2), (None,))[0] == "halves" and temps[found.group(2)][1] == found.group(1):
        return [fields[found.group(1)]], "copy"
    found = re.fullmatch(rf"\t+{d}->(\w+) = \(uint16_t\)\((\w+) >> 16u\);", line)
    if found and temps.get(found.group(2), (None,))[0] == "halves" and temps[found.group(2)][2] == found.group(1):
        return [fields[found.group(1)]], "copy"
    return None


DECLARATION = r"\t(?:const )?(?:struct \w+ \**|u?int\d+_t \**|bool )"


def drop_declaration(lines, variable):
    """The function's lines without 'variable' in its declaration (a declaration left empty goes whole); True when
    a whole line went."""
    for index, line in enumerate(lines):
        found = re.fullmatch(rf"({DECLARATION})(\w+ = [^,;]+(?:, \**\w+ = [^,;]+)*);", line)
        if found is None:
            continue
        items = found.group(2).split(", ")
        kept = [item for item in items if item.split(" = ")[0] != variable]
        if len(kept) == len(items):
            continue
        if kept:
            lines[index] = found.group(1) + ", ".join(kept) + ";"
            return False
        del lines[index]
        return True
    return False


def rewrite(text, name, ram_h):
    """The function's C with each run that copies a whole record as one assignment (the module's docstring)."""
    lines = text.split("\n")
    index = 0
    while index < len(lines):
        start = re.match(r"^\t+(?:AS(?:16|32)\()?(\w+)->", lines[index]) or \
            re.match(r"^\t+\w+ = \(?(?:AS(?:16|32)\()?(\w+)->", lines[index])
        if start is None:
            index += 1
            continue
        # (the run's two pointers: from its first line that writes through one, the other the one it reads)
        best = None
        for end in range(index + 1, min(len(lines), index + 40) + 1):
            pair = None
            for line in lines[index:end]:
                found = re.match(r"^\t+(?:AS(?:16|32)\()?(\w+)->\w+\)? = .*?\b(?:AS(?:16|32)\()?(\w+)->", line)
                if found and found.group(1) != found.group(2):
                    pair = found.groups()
                    break
            if pair is None:
                continue
            dst, src = pair
            struct = pointer_struct(text, dst)
            if struct is None or struct != pointer_struct(text, src):
                continue
            fields, size = layout(ram_h, struct)
            if fields is None:
                continue
            temps, covered, ok = {}, [], True
            for line in lines[index:end]:
                found = line_bytes(line, dst, src, fields, temps)
                if found is None:
                    ok = False
                    break
                covered += found[0]
            if not ok:
                break
            bytes_seen = [offset + n for offset, length in covered for n in range(length)]
            if sorted(bytes_seen) == list(range(size)):
                best = (end, dst, src, list(temps))
        if best is None:
            index += 1
            continue
        end, dst, src, temps = best
        indent = re.match(r"^\t+", lines[index]).group(0)
        rest = lines[:index] + lines[end:]
        for temp in temps:
            if any(re.search(rf"\b{temp}\b", line) for line in rest if not re.match(DECLARATION, line)):
                stop(name, f"{temp} is read outside the copy of the record")
        lines[index:end] = [f"{indent}*{dst} = *{src};"]
        index += 1
        for temp in temps:
            index -= drop_declaration(lines, temp)
        done.add(name)
    return "\n".join(lines)


def rewrite_function(text, name, ram_h):
    """rewrite() for a function of the option: one that it changes nothing in stops."""
    new = rewrite(text, name, ram_h)
    if new == text:
        stop(name, "no run of lines copies a whole record")
    return new


def check_used(names):
    """Each function of the option is one of the program's."""
    from . import memory
    missing = sorted(set(memory.STATE_WHOLE_RECORD_COPIES) - names)
    if missing:
        raise SystemExit("STATE_WHOLE_RECORD_COPIES: no function " + ", ".join(missing))
