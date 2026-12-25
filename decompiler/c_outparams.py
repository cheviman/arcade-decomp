"""
Name:        c_outparams.py
Description: over the written C: a function that copies locals back into out parameters before every return works
             on one struct of its caller's instead (memory.C_OUT_PARAMS; off by default)
Version:     0.2.0
Created:     22-12-2026
Modified:    22-12-2026
Author:      Sebastian Toyos

A function the decompiler wrote with out parameters reads each into a local at its head (x = *p_x) and writes it
back before each return.

{function: {"name": struct, "comment": text}}: the values live in one struct of the caller's. The function reads
and writes its fields where it used its locals; its one caller fills the struct before its first call and hands
the fields back at its end, keeping the upper half it held of a 16-bit field. The same values, because the struct
is the caller's own: nothing else the function writes can be it, and every return handed every local back.

It takes whatever out parameters the function has: with a pass before it that leaves fewer (result_params.py makes
a result no call reads a local), the struct has those members only, and with none left nothing is done. Every
other function keeps its copies at each return.
"""
import re
from pathlib import Path

try:
    from decompiler import c_widths
except ImportError:    # (run as a script)
    import c_widths

COPY = re.compile(r"^\t+\*p_(\w+) = (?:\w+|\(\*p_\1 & 0x[0-9A-F]+u\) \| (?:\w+|\(\w+ & 0x[0-9A-F]+u\)));$")


def copies_before(body, at):
    """The first line of the run of copies that ends before line 'at'."""
    first = at
    while first and COPY.match(body[first - 1]):
        first -= 1
    return first


def unbrace(body, at):
    """body[at] alone inside its braces under an if or else: without them."""
    if 1 < at < len(body) - 1 and body[at - 1].strip() == "{" and body[at + 1].strip() == "}" \
            and body[at - 2].strip().startswith(("if (", "else")):
        del body[at + 1], body[at - 1]


def split_arguments(text):
    """The arguments of a call's inside."""
    found, depth, start = [], 0, 0
    for at, char in enumerate(text):
        depth += (char in "([") - (char in ")]")
        if char == "," and not depth:
            found.append(text[start:at].strip())
            start = at + 1
    found.append(text[start:].strip())
    return found


def struct_callee(body, parameters, local_types):
    """Rewrites a function onto the struct; returns the fields [(name, type)] and the body."""
    fields, names = [], [name[2:] for name in parameters]
    drop = set()
    for word in names:
        heads = [at for at, line in enumerate(body)
                 if re.match(rf"\t\w+ {word} = (?:\(\w+\))?\*p_{word};$", line)]
        if len(heads) != 1:
            raise ValueError(f"c_outparams: no local for p_{word}")
        fields.append((word, body[heads[0]].split()[0]))
        drop.add(heads[0])
    for at, line in enumerate(body + ["return;"]):    # (and the function's end)
        if line.strip() == "return;" and not (at == len(body) and body[-1].strip() == "return;"):
            first = copies_before(body, at)
            if sorted(COPY.match(copy).group(1) for copy in body[first:at]) != sorted(names):
                raise ValueError("c_outparams: a return does not hand every value back")
            drop.update(range(first, at))
    new = [line for at, line in enumerate(body) if at not in drop]
    pattern = re.compile(r"(?<![\w.>])(" + "|".join(names) + r")\b")
    new = [line if line.lstrip().startswith(("/*", "//")) else pattern.sub(r"test->\1", line) for line in new]
    if any(re.search(rf"\bp_({'|'.join(names)})\b", line) for line in new):
        raise ValueError("c_outparams: an out parameter is used beyond its copies")
    for at in range(len(new) - 1, -1, -1):
        if at < len(new) and new[at].strip() == "return;":
            unbrace(new, at)
    while new and not new[0].strip():
        del new[0]
    return fields, new


def struct_caller(body, callee, fields, struct, first_param):
    """The one caller: a struct of its own in place of the locals it passed."""
    call = re.compile(rf"\b{callee}\((.*)\);$")
    passed = {tuple(split_arguments(found.group(1))[first_param:]) for found in map(call.search, body) if found}
    if len(passed) != 1:
        raise ValueError("c_outparams: the calls pass different values")
    passed = passed.pop()
    start = copies_before(body, len(body))
    head, tail = body[:start], body[start:]
    before_calls, after = [], []
    for (field, kind), argument in zip(fields, passed):
        cast = "" if kind == "uint32_t" else f"({kind})"
        if argument == f"p_{field}":    # (passed on as it came)
            before_calls.append(f"\ttest.{field} = *p_{field};")
            after.append(f"\t*p_{field} = test.{field};")
            if any(re.search(rf"\bp_{field}\b", line) and not call.search(line) for line in body):
                raise ValueError(f"c_outparams: p_{field} is used beside the calls")
            continue
        if argument != f"&{field}":
            raise ValueError(f"c_outparams: the call passes {argument} for {field}")
        uses = [at for at, line in enumerate(head)
                if line is not None and re.search(rf"(?<![\w.>]){field}\b", line) and not call.search(line)]
        declared = [at for at in uses if re.match(rf"\tuint32_t {field} = \*p_{field};$", head[at])]
        if len(declared) != 1:
            raise ValueError(f"c_outparams: no local {field} in the caller")
        rest = [at for at in uses if at != declared[0]]
        wrapped = f"({field} & 0xFFFFu)"
        if not rest:
            head[declared[0]] = None
            before_calls.append(f"\ttest.{field} = {cast}*p_{field};")
            # (the copy back is the masked one, or a plain one where nothing reads the upper half: result_forms)
            tail = [f"\t*p_{field} = test.{field};" if line == f"\t*p_{field} = {field};"
                    else line.replace(wrapped, f"test.{field}") for line in tail]
            if any(re.search(rf"(?<![\w.>]){field}\b", line) for line in tail):
                raise ValueError(f"c_outparams: {field} is used after its local went to the struct")
            continue
        before_calls.append(f"\ttest.{field} = {cast}{field};")
        for at in reversed(rest):
            indent = head[at][:len(head[at]) - len(head[at].lstrip())]
            merged = re.match(rf"\t+{field} = \({field} & ~0xFFFFu\) \| (.*);$", head[at])
            constant = re.match(rf"\t+{field} = (0x[0-9A-Fa-f]+)u;$", head[at])
            if merged:
                head[at] = f"{indent}test.{field} = {merged.group(1)};"
            elif constant:
                head.insert(at + 1, f"{indent}test.{field} = {int(constant.group(1), 16) & 0xFFFF:#x}u;")
            else:
                raise ValueError(f"c_outparams: {head[at].strip()}")
        tail = [f"\t*p_{field} = ({field} & 0xFFFF0000u) | test.{field};" if line == f"\t*p_{field} = {field};"
                else line for line in tail]
    head = [line for line in head if line is not None]
    head = [call.sub(lambda found: f"{callee}({', '.join(split_arguments(found.group(1))[:first_param])}, &test);",
                     line) for line in head]
    last = max(at for at, line in enumerate(head) if re.match(r"\t(?!\t)\w[\w ]*[ *]\w+ = [^;]*;$", line)
               or re.match(r"\tuint32_t \w+ = \*p_\w+;$", line))
    head.insert(last + 1, f"\tstruct {struct} test;")
    blank = head.index("", last)
    head[blank + 1:blank + 1] = before_calls + [""]
    return head + after + tail


def rewrite(out_dir, structs):
    """Rewrites the functions of 'structs', their callers and their prototypes under 'out_dir'."""
    out_dir = Path(out_dir)
    sources = [path for path in sorted(out_dir.rglob("*.c")) if "sound" not in path.parts]
    texts = {path: path.read_bytes().decode("ascii") for path in sources}
    newlines = {path: "\r\n" if "\r\n" in text else "\n" for path, text in texts.items()}
    texts = {path: text.replace("\r\n", "\n") for path, text in texts.items()}
    header = out_dir / "game.h"
    head_text = header.read_bytes().decode("ascii")
    newline = "\r\n" if "\r\n" in head_text else "\n"
    head_text = head_text.replace("\r\n", "\n")
    counts = {"structs": 0, "copy lines gone": 0}
    changed = set()
    for callee, setting in structs.items():
        struct = setting["name"]
        for path in sources:
            lines = texts[path].split("\n")
            found = [f for f in c_widths.functions_of(lines) if f[0] == callee]
            if found:
                break
        else:
            raise ValueError(f"c_outparams: no function {callee}")
        _, head, first, end = found[0]
        signature = re.match(rf"(.*\b{callee})\((.*)\)$", lines[head])
        parameters = split_arguments(signature.group(2))
        out = [p for p in parameters if re.match(r"uint32_t \*p_\w+$", p)]
        if not out:
            continue
        if parameters[-len(out):] != out:
            raise ValueError("c_outparams: the out parameters are not the last")
        first_param = len(parameters) - len(out)
        kept = parameters[:first_param]
        old_counted = sum(bool(COPY.match(line)) for line in lines[first:end])
        fields, body = struct_callee(lines[first:end], [p.split("*")[1] for p in out], None)
        counts["copy lines gone"] += old_counted
        new_signature = f"{signature.group(1)}({', '.join(kept + [f'struct {struct} *test'])})"
        lines[head] = new_signature
        lines[first:end] = body
        texts[path] = "\n".join(lines)
        changed.add(path)
        callers = []
        for other in sources:
            lines = texts[other].split("\n")
            for name, at, start, stop in c_widths.functions_of(lines):
                if name != callee and any(re.search(rf"\b{callee}\(", line) for line in lines[start:stop]):
                    callers.append((other, name, start, stop))
        if len(callers) != 1:
            raise ValueError(f"c_outparams: {callee} has {len(callers)} callers")
        other, _, start, stop = callers[0]
        lines = texts[other].split("\n")
        lines[start:stop] = struct_caller(lines[start:stop], callee, fields, struct, first_param)
        texts[other] = "\n".join(lines)
        changed.add(other)
        members = "".join(f"\t{kind} {field};\n" for field, kind in fields)
        declaration = f"/* {setting['comment']} */\nstruct {struct}\n{{\n{members}}};\n\n"
        prototype = re.search(rf"(?m)^[\w *]*\b{callee}\([^\n]*\);\n", head_text)
        head_text = head_text[:prototype.start()] + new_signature + ";\n" + head_text[prototype.end():]
        # (the struct stands before the first prototype)
        at = re.search(r"(?m)^(?!typedef|#|static)\w[\w *]*\b\w+\([^\n]*\);\n", head_text).start()
        head_text = head_text[:at] + declaration + head_text[at:]
        counts["structs"] += 1
    for path in changed:
        path.write_bytes(texts[path].replace("\n", newlines[path]).encode("ascii"))
    header.write_bytes(head_text.replace("\n", newline).encode("ascii"))
    return counts


if __name__ == "__main__":    # (py c_outparams.py DIR: a copy rewritten in place, with the game's settings)
    import sys
    print(rewrite(sys.argv[1], {"check_hit": {"name": "hit_test", "comment": "What check_hit's last test left."}}))
