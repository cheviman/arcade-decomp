# license:BSD-3-Clause
# copyright-holders:Sebastian Toyos
"""
Name:        merge_versions.py
Description: merges the decompiled C of the versions of a game's program into one tree that runs any of them,
             picked when the game runs
Version:     0.3.0
Created:     27-11-2026
Modified:    29-11-2026
Author:      Sebastian Toyos

Usage: python tools/merge_versions.py [--out DIR]   (the game's shim: the versions and their trees from its profile)

Each version is decompiled on its own (tools/decompile.py --set SET, and decompile_sound.py), the C of each checked
against its own scenarios; this writes the C of all of them in one:
  - a function every version has alike is written once; one the versions write differently is a variant, written once
    for each group of versions that write it alike, as NAME_TAG with the tag of the group's first version, its copies
    next to each other; a function only some versions have, alike, keeps its name;
  - a copy written for one version calls that version's copies and uses its own names (NAME_TAG); a copy written for
    several calls the copy they share where they share one, and the dispatcher NAME (versions.c, a switch on the
    profile's selector) where they do not, and reads an address through NAME, which picks it (VERSIONED in the
    runtime's support headers); code every version shares does the same;
  - a function a port's console build puts its own in place of (CONSOLE_ORIGINAL(NAME), from its console/replaced.txt)
    is the console's in every version: a variant's copies are written as for any other, every call is to NAME (the
    console's), and the dispatcher of all its copies is CONSOLE_ORIGINAL(NAME), the original the console's calls (the
    board's build has no console: there it is NAME), over the copies with the first version's signature (a version
    whose copy takes or gives other values keeps its own, which its code calls: said as the merge runs); a board's function (BOARD_ORIGINAL) is called by nothing and gets
    no dispatcher;
  - "alike" is the same text meaning the same thing: a macro whose text differs between versions that is no address
    (a forced name) and a structure whose shape differs are each version's own (NAME_TAG, struct NAME_TAG), and two
    versions write a function alike only if those it uses are the same in both;
  - the headers: a macro all have the same once; an address whose value differs as NAME_TAG for each version and
    NAME = VERSIONED(...) of them all, in the selector's order; a forced macro and a structure whose shape differs as
    each version's, tagged; a structure of the profile's unions as one with every version's views in its union (the
    same bytes); the prototypes of the merged functions; the registries of the tables each version loads, picked when
    the game runs.
The lists come from the versions' headers. The game's program is the tree's top (game.h, ram.h, table.c) and the sound
program its sound/ (sound.h, tables.c).
"""
import os
import re
import sys
from collections import OrderedDict
from pathlib import Path

SIGNATURE = re.compile(r"^[A-Za-z_][\w \*]*\b(\w+)\s*\((.*)\)\s*$")
# (a definition the board's or a console's build puts its own in place of: KIND_ORIGINAL(name)(parameters))
ORIGINAL = re.compile(r"\b(BOARD|CONSOLE)_ORIGINAL\((\w+)\)\((.*)\)\s*$")
DEFINE = re.compile(r"^#define (\w+)")
STRUCT = re.compile(r"^(struct|union) (\w+)$")
ASSERT = re.compile(r"^_Static_assert\(sizeof\(struct (\w+)\)")

def parse_file(path):
    with open(path, encoding="utf-8") as f:
        lines = f.read().splitlines()

    n = len(lines)
    func_entries = []  # (comment_start, sig_idx, end_idx)
    i = 0
    while i < n - 1:
        line = lines[i]
        m = SIGNATURE.match(line)
        if m and not line.startswith(("#", "/*", " ", "\t")) and lines[i + 1] == "{":
            j = i + 2
            while j < n and lines[j] != "}":
                j += 1
            # Find comment block above
            # (the comment right above it: from the line its "/*" is on to the "*/" just above the signature)
            comment_start = i
            if i > 0 and lines[i - 1].rstrip().endswith("*/"):
                k = i - 1
                while k > 0 and "/*" not in lines[k]:
                    k -= 1
                comment_start = k
            func_entries.append((comment_start, i, j))
            i = j + 1
        else:
            i += 1

    if func_entries:
        header_end = func_entries[0][0]
    else:
        header_end = n

    header = lines[:header_end]
    while header and header[-1] == "":
        header.pop()

    funcs = OrderedDict()
    for comment_start, sig_idx, end_idx in func_entries:
        m = SIGNATURE.match(lines[sig_idx])
        name, params, console = m.group(1), m.group(2), False
        original = ORIGINAL.search(lines[sig_idx])
        if original:
            params = original.group(3)
            if original.group(1) == "BOARD":
                name = f"BOARD_ORIGINAL({original.group(2)})"   # (the board's own runs in its place: nothing
                # calls the original)
            else:
                name, console = original.group(2), True     # (the console's own calls it: its versions' dispatcher)
        comment = lines[comment_start:sig_idx]
        body = lines[sig_idx:end_idx + 1]
        funcs[name] = {
            "comment": comment,
            "body": body,
            "sig": lines[sig_idx],
            "params": params,
            "console": console,
        }

    return header, funcs


def get_return_type(sig_line):
    m = SIGNATURE.match(sig_line)
    if not m:
        return "void"
    name = m.group(1)
    line_without_params = sig_line[:sig_line.rfind("(")]
    parts = line_without_params.split()
    if len(parts) < 2:
        return "void"
    return " ".join(parts[:-1])


def get_param_names(params_str):
    if not params_str or params_str.strip() == "void" or params_str.strip() == "":
        return []
    params = [p.strip() for p in params_str.split(",")]
    names = []
    for p in params:
        if not p:
            continue
        identifiers = re.findall(r'\b[A-Za-z_]\w*\b', p)
        if identifiers:
            names.append(identifiers[-1])
    return names


def get_param_types(params_str):
    if not params_str or params_str.strip() == "void" or params_str.strip() == "":
        return []
    params = [p.strip() for p in params_str.split(",")]
    types = []
    for p in params:
        if not p:
            continue
        match = re.search(r'\b[A-Za-z_]\w*\s*$', p)
        if match:
            type_part = p[:match.start()].strip()
            types.append(type_part)
        else:
            types.append(p)
    return types


def renamer(names, tag, calls_only):
    """A function renaming each of 'names' to NAME_TAG in a line: its calls (NAME followed by '('), or every use"""
    if not names:
        return lambda line: line
    alternatives = "|".join(re.escape(name) for name in sorted(names, key=len, reverse=True))
    if calls_only:
        pattern = re.compile(r"\b(" + alternatives + r")(\s*\()")
        return lambda line: pattern.sub(lambda m: m.group(1) + "_" + tag + m.group(2), line)
    pattern = re.compile(r"\b(" + alternatives + r")\b")
    return lambda line: pattern.sub(lambda m: m.group(1) + "_" + tag, line)


def struct_renamer(names, tag):
    if not names:
        return lambda line: line
    pattern = re.compile(r"\bstruct (" + "|".join(re.escape(name) for name in names) + r")\b")
    return lambda line: pattern.sub(lambda m: "struct " + m.group(1) + "_" + tag, line)



def used_names(body, names):
    """The names of 'names' a function's body uses (past its signature), and 'struct NAME' of 'structs'"""
    text = "\n".join(body[1:])
    return {name for name in names if re.search(r"\b" + re.escape(name) + r"\b", text)}


def merge_functions(dirs, out_dir, tags, selector, bound, forced, structs, definitions, skips=(), include="game.h"):
    """The functions of the versions' trees merged into out_dir (see the module's notes): their counts. 'definitions'
    is each version's {name: its header lines} of the forced names and the structures, which tell apart the versions
    that write a function alike but mean another thing by a name it uses"""
    bound = set(bound) | set(forced)
    count = len(dirs)
    skips = tuple(skip.rstrip("/") + "/" for skip in skips)

    def c_files(root):
        found = set()
        for folder, _, files in os.walk(root):
            for f in files:
                rel = os.path.relpath(os.path.join(folder, f), root).replace("\\", "/")
                if f.endswith(".c") and f not in ("table.c", "tables.c", "versions.c") and not rel.startswith(tuple(skips)):
                    found.add(rel)
        return found

    files = [c_files(root) for root in dirs]
    data = [{rel: parse_file(os.path.join(root, rel)) for rel in found} for root, found in zip(dirs, files)]

    def all_functions(tree):
        found = {}
        for rel in sorted(tree):
            for name, f in tree[rel][1].items():
                if name in found:
                    raise SystemExit(f"{name} twice ({found[name]['file']} and {rel})")
                found[name] = dict(f, file=rel)
        return found

    functions = [all_functions(tree) for tree in data]
    meaningful = set(forced) | {f"struct {name}" for name in structs}
    meaning_names = sorted(forced) + [f"struct {name}" for name in sorted(structs)]
    addresses = sorted(set(bound) - set(forced))

    def key_of(version, f):
        """What a version's copy of a function is: its body, and what the forced names and structures it uses mean in
        that version"""
        used = used_names(f["body"], meaning_names) if meaningful else set()
        # (a macro over a structure means what the structure is: PLAYER(x), the same text in versions whose struct
        # player differs)
        for name in list(used):
            for line in definitions[version].get(name, ()):
                used |= {f"struct {found}" for found in re.findall(r"\bstruct (\w+)", line) if found in structs}
        # (an address a case label uses has to be a constant: versions that have it at different places write the
        # function each its own way)
        cases = "\n".join(line for line in f["body"] if re.match(r"^\s*case\b", line))
        if cases and addresses:
            used |= used_names(["", cases], addresses)
        return tuple(f["body"]), tuple((name, tuple(definitions[version].get(name, ()))) for name in sorted(used))

    # each function's versions, in groups of the ones that have it alike: {name: [[version, ...], ...]}
    groups = {}
    for name in sorted(set().union(*functions)):
        found = OrderedDict()
        for version in range(count):
            if name in functions[version]:
                found.setdefault(key_of(version, functions[version][name]), []).append(version)
        groups[name] = list(found.values())
    present = {name: [version for group in found for version in group] for name, found in groups.items()}
    variants = {name for name, found in groups.items() if len(found) > 1}
    shared = {name for name, found in groups.items() if len(found) == 1 and len(found[0]) == count}

    def copy_name(name, group):
        """The name of a variant's copy for a group of versions: its first version's tag"""
        tag = tags[group[0]]
        return name[:-1] + "_" + tag + ")" if name.startswith("BOARD_ORIGINAL(") else name + "_" + tag

    copy_of_version = {name: {version: copy_name(name, group) for group in groups[name] for version in group}
                       for name in variants}

    # (a copy's name must be no function's name already: test_coin_setting_page_2p)
    taken = set().union(*functions)
    clashes = sorted({copy for copies in copy_of_version.values() for copy in copies.values() if copy in taken})
    if clashes:
        raise SystemExit("names a variant's copy would take: " + ", ".join(clashes))

    # (a console's function is the console's in every version: its copies are its versions' and the dispatcher, which
    # code calls NAME, is the original the console's calls)
    console = {name for tree in functions for name, f in tree.items() if f["console"]}
    partial = sorted(name for name in console if name not in shared and name not in variants)
    if partial:
        raise SystemExit("functions a console puts its own in place of that some versions lack: " + ", ".join(partial))

    callable_variants = sorted((name for name in variants if "(" not in name), key=len, reverse=True)
    call = re.compile(r"\b(" + "|".join(map(re.escape, callable_variants)) + r")(\s*\()") if callable_variants else None
    dispatched = {}     # {dispatcher's name: (the variant's name, the indexes of its groups it picks among)}
    group_index = {name: {version: index for index, group in enumerate(found) for version in group}
                   for name, found in groups.items() if name in variants}

    # (the console's function stands for the copies with the first version's signature: a version whose copy takes or
    # gives other values keeps its own, the arcade's, which its code calls)
    def signature_of(f):
        return tuple(get_param_types(f["params"])), get_return_type(f["sig"])

    console_picked = {}
    for name in sorted(console & variants):
        first = signature_of(functions[groups[name][0][0]][name])
        console_picked[name] = tuple(index for index, group in enumerate(groups[name])
                                     if signature_of(functions[group[0]][name]) == first)
        own = [tags[version] for index in range(len(groups[name])) if index not in console_picked[name]
               for version in groups[name][index]]
        if own:
            print(f"{name}: the console's in place of {' '.join(tags[v] for i in console_picked[name] for v in groups[name][i])}"
                  f"; {' '.join(own)} keep their own (another signature)")
    console_versions = {name: sorted(version for index in picked for version in groups[name][index])
                        for name, picked in console_picked.items()}

    def dispatcher(name, versions):
        """The dispatcher code written for these versions calls: NAME when it picks among all of the variant's copies
        (or, for a console's function, among those the console's stands for), NAME_TAG_TAG (the tags of its copies)
        when among some (code of some versions only: their copies may take what the others' do not)"""
        picked = tuple(sorted({group_index[name][version] for version in versions}))
        if name in console_picked:
            own = name if picked == console_picked[name] \
                else name + "_" + "_".join(tags[groups[name][index][0]] for index in picked)
        else:
            own = name if len(picked) == len(groups[name]) \
                else name + "_" + "_".join(tags[groups[name][index][0]] for index in picked)
        dispatched[own] = (name, picked)
        return own

    namers = {}

    def namer(versions):
        """What a copy written for these versions calls and uses: the variant the versions share where they do, or a
        dispatcher; the versions' own names (an address, a forced macro, a structure) when it is one version's, the
        forced macros and structures of its first version's when they mean the same in all of them (key_of), the
        addresses' pick otherwise"""
        versions = tuple(versions)
        if versions in namers:
            return namers[versions]
        first = tags[versions[0]]

        def calls(match):
            if match.group(1) in console_picked and set(versions) <= set(console_versions[match.group(1)]):
                return dispatcher(match.group(1), console_versions[match.group(1)]) + match.group(2)
            copies = {copy_of_version[match.group(1)][version] for version in versions}
            if len(copies) == 1:
                return copies.pop() + match.group(2)
            return dispatcher(match.group(1), versions) + match.group(2)

        rename_structs = struct_renamer(structs, first)
        if len(versions) == 1:
            rename_names = renamer(bound, first, calls_only=False)
        else:
            # (an address at the same place in all of them is its first's, a constant: a case label may use it)
            alike = {name for name in addresses
                     if definitions[versions[0]].get(name) and all(
                         rename_define((definitions[version].get(name) or [""])[0], "") ==
                         rename_define(definitions[versions[0]][name][0], "") for version in versions)}
            rename_names = renamer(set(forced) | alike, first, calls_only=False)
        namers[versions] = lambda line: rename_structs(rename_names(call.sub(calls, line) if call else line))
        return namers[versions]

    def written(name, f, versions, copy=None):
        line_of = namer(versions)
        body = [line_of(line) for line in f["body"]]
        if copy is not None and f["console"]:
            body[0] = body[0].replace(f"CONSOLE_ORIGINAL({name})", copy, 1)
        elif copy is not None:
            # (the copy's own name in its signature, which the calls' rename leaves when the versions differ)
            body[0] = re.sub(r"\b" + re.escape(name) + r"(\s*\()", copy + r"\1", body[0], count=1) \
                if "(" not in name else body[0].replace(name, copy, 1)
        return f["comment"] + body

    def emit(out, lines):
        while out and out[-1] == "":
            out.pop()
        if out:
            out.append("")
        out.extend(lines)

    output = {}
    done = set()
    for rel in sorted(set().union(*files)):
        having = [version for version in range(count) if rel in data[version]]
        out = list(data[having[0]][rel][0])
        for version in having:
            for name in data[version][rel][1]:
                if name in done:
                    continue
                done.add(name)
                if name in variants:
                    for group in groups[name]:
                        emit(out, written(name, functions[group[0]][name], group, copy_name(name, group)))
                else:
                    emit(out, written(name, functions[present[name][0]][name], present[name]))
        while out and out[-1] == "":
            out.pop()
        output[rel] = out

    # (the entries of the reset and the interrupts, table.c's, are code every version shares)
    table = os.path.join(dirs[0], "table.c")
    if os.path.exists(table) and call:
        with open(table, encoding="utf-8") as f:
            for line in f.read().splitlines():
                for m in call.finditer(line):
                    dispatcher(m.group(1), console_versions.get(m.group(1), range(count)))
    for name, versions in console_versions.items():
        dispatcher(name, versions)

    clashes = sorted(own for own, (name, _) in dispatched.items() if own != name and own in taken)
    if clashes:
        raise SystemExit("names a dispatcher would take: " + ", ".join(clashes))
    incompatible = []
    for own, (name, picked) in sorted(dispatched.items()):
        copies = [functions[groups[name][index][0]][name] for index in picked]
        returns = {get_return_type(f["sig"]) for f in copies} - {"void"}
        if len({tuple(get_param_types(f["params"])) for f in copies}) > 1 or len(returns) > 1:
            incompatible.append(f"incompatible: {own} (" + "; ".join(f["sig"] for f in copies) + ")")
    if incompatible:
        raise SystemExit("\n".join(incompatible))

    for rel, lines in output.items():
        out_path = os.path.join(out_dir, rel)
        os.makedirs(os.path.dirname(out_path) or ".", exist_ok=True)
        with open(out_path, "w", encoding="utf-8", newline="\n") as f:
            f.write("\n".join(lines) + "\n")

    versions_lines = [
        "/* The functions the versions have with code of their own that code they share calls: each runs the version's",
        "   own (generated by tools/merge_versions.py) */",
        f'#include "{include}"',
    ]
    for own, (name, picked) in sorted(dispatched.items()):
        copies = [(groups[name][index], functions[groups[name][index][0]][name]) for index in picked]
        returns = [get_return_type(f["sig"]) for _, f in copies]
        ret = next((kind for kind in returns if kind != "void"), "void")
        first = copies[0][1]
        args = ", ".join(get_param_names(first["params"]))
        body = [f"\tswitch ({selector})", "\t{"]
        for index, (group, f) in enumerate(copies):
            last = index == len(copies) - 1
            body += ["\tdefault:"] if last else [f"\tcase {version}:" for version in group]
            target = f"{copy_name(name, group)}({args})"
            returned = get_return_type(f["sig"])
            if ret == "void":
                body += [f"\t\t{target};", "\t\treturn;"]
            elif returned == "void":
                body += [f"\t\t{target};", "\t\treturn 0u;"]
            else:
                body += [f"\t\treturn {target};"]
        body.append("\t}")
        defined = f"CONSOLE_ORIGINAL({own})" if own in console else own
        versions_lines += ["", f"{ret} {defined}({first['params']})", "{"] + body + ["}"]
    with open(os.path.join(out_dir, "versions.c"), "w", encoding="utf-8", newline="\n") as f:
        f.write("\n".join(versions_lines) + "\n")
    return {"shared": len(shared), "variants": len(variants),
            "copies": sum(len(groups[name]) for name in variants),
            "of some versions": len(groups) - len(shared) - len(variants), "dispatchers": len(dispatched)}


def items(lines):
    """[(key, [lines])]: a define, a structure's block, a static assert or any other line, keyed for the other
    versions'"""
    found = []
    index = 0
    while index < len(lines):
        line = lines[index]
        define, struct, check = DEFINE.match(line), STRUCT.match(line), ASSERT.match(line)
        if struct and index + 1 < len(lines) and lines[index + 1] == "{":
            end = index + 2
            while lines[end] != "};":
                end += 1
            found.append((("struct", struct.group(2)), lines[index:end + 1]))
            index = end + 1
            continue
        if define:
            found.append((("define", define.group(1)), [line]))
        elif check:
            found.append((("assert", check.group(1)), [line]))
        elif line.startswith("extern "):
            found.append((("extern", line), [line]))
        else:
            found.append((("line", line), [line]))
        index += 1
    return found


def union_members(lines):
    """The members of a structure's union, by name: a nested structure ("\t\tstruct" to "\t\t} NAME;") or a line"""
    members, index = [], 0
    while index < len(lines):
        line = lines[index]
        if line == "\t\tstruct":
            end = index
            while not re.match(r"^\t\t\} (\w+);$", lines[end]):
                end += 1
            members.append((re.match(r"^\t\t\} (\w+);$", lines[end]).group(1), lines[index:end + 1]))
            index = end + 1
        else:
            members.append((re.search(r"(\w+)(\[[^]]*\])?;$", line).group(1), [line]))
            index += 1
    return members


def merge_union(name, versions):
    """A structure whose versions differ only in the members of its union (views of the same bytes): the first's,
    with the views only the others have added (the sound program's channel: each effect's)"""
    def parts(lines):
        start = lines.index("\tunion")
        end = lines.index("\t};", start)
        return lines[:start + 2], lines[start + 2:end], lines[end:]
    head, members, tail = parts(versions[0])
    have = dict(union_members(members))
    out = list(members)
    for other in versions[1:]:
        other_head, other_members, other_tail = parts(other)
        if other_head != head or other_tail != tail:
            raise SystemExit(f"header: struct {name} differs outside its union")
        for member, lines in union_members(other_members):
            if member in have and have[member] != lines:
                raise SystemExit(f"header: struct {name}'s {member} differs")
            if member not in have:
                have[member] = lines
                out += lines
    return head + out + tail


def tagged_structs(text, structs, tag):
    return re.sub(r"\bstruct (" + "|".join(map(re.escape, sorted(structs))) + r")\b",
                  lambda m: "struct " + m.group(1) + "_" + tag, text) if structs else text


def rename_define(line, tag):
    return re.sub(r"^#define (\w+)", lambda m: "#define " + m.group(1) + "_" + tag, line, count=1)


def merge_header(headers, bound, forced, structs, tags, unions=()):
    """The versions' ram.h (or sound.h) in one: a line all have alike once; an address whose value differs as one
    NAME_TAG for each version that has it and NAME = VERSIONED(...) of them all; a forced macro and a structure whose
    shape differs as one of each version's, tagged; a structure of the profile's unions as one with every view"""
    versions = [dict(items(header)) for header in headers]
    ends = [max(i for i, line in enumerate(header) if line.startswith("#endif")) for header in headers]
    # (the first version's items as it has them, blank lines and repeats too; one a later version adds goes right after
    # what comes before it in that version, the last define, structure or other line it shares: inside the same packed
    # section of the header, next to its kin)
    base_order = [key for key, _ in items(headers[0][:ends[0]])]
    seen = set(base_order)
    after = OrderedDict()       # {anchor key (None: the start): [keys a later version adds after it]}
    for header, end in zip(headers[1:], ends[1:]):
        anchor = None
        for key, _ in items(header[:end]):
            if key in seen:
                if key[0] != "line":
                    anchor = key
                continue
            if key[0] == "line":
                continue
            seen.add(key)
            after.setdefault(anchor, []).append(key)
            anchor = key
    later = {key for keys in after.values() for key in keys}
    order, placed = [], set()

    def place(key):
        order.append(key)
        if key not in placed:
            placed.add(key)
            for added in after.get(key, ()):
                place(added)
    for added in after.get(None, ()):
        place(added)
    for key in base_order:
        place(key)
    over = re.compile(r"\bstruct (" + "|".join(map(re.escape, sorted(structs))) + r")\b") if structs else None
    out = []
    for key in order:
        kind, name = key
        if key in later and kind == "struct":
            out.append("")
        found = [(version, found[key]) for version, found in enumerate(versions) if key in found]
        lines = found[0][1]
        alike = all(other == lines for _, other in found)
        if kind == "define":
            if name in forced or (over and over.search(lines[0])):
                for version, other in found:
                    out.append(tagged_structs(rename_define(other[0], tags[version]), structs, tags[version]))
            elif alike:
                out += lines
            elif name in bound:
                for version, other in found:
                    out.append(rename_define(other[0], tags[version]))
                having = {version for version, _ in found}
                picks = [f"{name}_{tags[version if version in having else found[0][0]]}" for version in range(len(tags))]
                out.append(f"#define {name} VERSIONED({', '.join(picks)})")
            else:
                raise SystemExit(f"header: {name} differs and is neither bound nor forced:\n  "
                                 + "\n  ".join(other[0] for _, other in found))
        elif kind == "struct" and name in structs:
            for index, (version, other) in enumerate(found):
                if index:
                    out.append("")
                out += [tagged_structs(line, {name}, tags[version]) for line in other]
        elif kind == "struct" and name in unions and not alike:
            out += merge_union(name, [other for _, other in found])
        elif kind == "struct" and not alike:
            raise SystemExit(f"header: struct {name} differs and is not one whose shape is each version's")
        elif kind == "assert" and name in structs:
            for version, other in found:
                out.append(tagged_structs(other[0], structs, tags[version]))
        else:
            out += [tagged_structs(line, structs, tags[found[0][0]]) for line in lines] \
                if key not in versions[0] else lines
        if key in later and kind == "struct":
            out.append("")
    out += headers[0][ends[0]:]
    return out


def signatures(out_dir, skips=()):
    """{name: its signature line} of every function of the merged tree (but in its folders 'skips')"""
    found = {}
    for path in sorted(Path(out_dir).rglob("*.c")):
        if path.relative_to(out_dir).parts[0] in skips:
            continue
        lines = path.read_text(encoding="utf-8").splitlines()
        for i, line in enumerate(lines[:-1]):
            m = SIGNATURE.match(line)
            if m and lines[i + 1] == "{" and not line.startswith(("#", "/*", " ", "\t")):
                original = ORIGINAL.search(line)
                found[f"{original.group(1)}_ORIGINAL({original.group(2)})" if original else m.group(1)] = line
    return found


def merge_prototypes(headers, out_dir, tags, skips=()):
    """The first version's game.h (or the merged sound.h) with the prototypes of the merged tree's functions (but in
    its folders 'skips': the game's leaves the sound's out): each function's, and its copies' next to it; the externs
    and the functions the later versions add after"""
    merged = signatures(out_dir, skips)
    prototype = re.compile(r"^[A-Za-z_][\w \*]*\b(\w+)\s*\((.*)\);$")
    base = headers[0]
    out, written = [], set()
    end = max(i for i, line in enumerate(base) if line.startswith("#endif"))
    for line in base[:end]:
        m = prototype.match(line)
        if not m:
            out.append(line)
            continue
        original = re.search(r"\b(BOARD|CONSOLE)_ORIGINAL\((\w+)\)", line)
        if original:
            kind, name = original.group(1), original.group(2)
            copies = [f"BOARD_ORIGINAL({name}_{tag})" if kind == "BOARD" else f"{name}_{tag}" for tag in tags]
            for key in [original.group(0)] + copies:
                if key in merged and key not in written:
                    out.append(merged[key] + ";")
                    written.add(key)
            continue
        name = m.group(1)
        found = [key for key in [name] + [f"{name}_{tag}" for tag in tags] if key in merged and key not in written]
        if not found and name not in written:
            out.append(line)    # (a function of the runtime's: the board's in place of the original)
        for key in found:
            out.append(merged[key] + ";")
            written.add(key)
    own = []
    for header in headers[1:]:
        own += [line for line in header if line.startswith("extern ") and line not in base and line not in own]
    rest = [name for name in merged if name not in written]
    if own or rest:
        out += ["", "/* what the later versions add */"] + own
        order = {}
        for header in headers:
            for i, line in enumerate(header):
                m = prototype.match(line)
                if m:
                    order.setdefault(m.group(1), (headers.index(header), i))
        out += [merged[name] + ";" for name in sorted(
            rest, key=lambda n: order.get(n, order.get(n.rsplit("_", 1)[0], (len(headers), 0))))]
        out.append("")
    out += base[end:]
    return out


def merge_table(tables, tags, kind="game"):
    """The versions' table.c (or tables.c) in one: each version's registry of the tables it loads, tagged, and the
    registries of all of them, picked when the game runs"""
    array = f"const {kind}_table {kind}_tables[]"
    starts = [next(i for i, line in enumerate(lines) if line.startswith(array)) for lines in tables]
    pointers = []
    for lines, start in zip(tables, starts):
        pointers += [line for line in lines[:start] if line.startswith("const void *") and line not in pointers]
    out = [line for line in tables[0][:starts[0]] if not line.startswith("const void *")]
    while out and out[-1] == "":
        out.pop()
    out += [""] + pointers + [""]
    counts = []
    for lines, at, tag in zip(tables, starts, tags):
        table = []
        for line in lines[at:]:
            table.append(line)
            if line.startswith(f"const size_t {kind}_table_count"):
                break
        table[0] = table[0].replace(f"{kind}_tables[]", f"{kind}_tables_{tag}[]")
        counts.append(table[-1].split("=")[1].strip().rstrip(";"))
        table[-1] = table[-1].replace(f"{kind}_table_count", f"{kind}_table_count_{tag}")
        out += table + [""]
    out += [f"/* the tables each version loads: the one of the version the game runs ({kind}/support.h) */",
            f"const {kind}_table *const {kind}_versions_tables[] = {{ "
            + ", ".join(f"{kind}_tables_{tag}" for tag in tags) + " };",
            f"const size_t {kind}_versions_table_counts[] = {{ {', '.join(counts)} }};"]
    return out


def lists(headers, unions=()):
    """(bound, forced, structs, definitions) from the versions' headers: the addresses whose value differs between any
    two, the macros no code they share may use (a text that differs and is no address, or a macro over a structure
    whose shape differs), those structures (but the profile's unions, merged as one), and each version's {forced name
    or 'struct NAME': its lines}"""
    found = [dict(items(header)) for header in headers]
    keys = set().union(*found)
    structs, bound, forced = set(), set(), set()
    for kind, name in keys:
        texts = [version[(kind, name)] for version in found if (kind, name) in version]
        if all(text == texts[0] for text in texts):
            continue
        if kind == "struct" and name not in unions:
            structs.add(name)
        elif kind == "define":
            (bound if name.endswith("_ADDRESS") else forced).add(name)
    over = re.compile(r"\bstruct (" + "|".join(map(re.escape, sorted(structs))) + r")\b") if structs else None
    for version in found:
        for (kind, name), lines in version.items():
            if kind == "define" and over and over.search(lines[0]):
                forced.add(name)
    definitions = [{**{name: version.get(("define", name), []) for name in forced | bound},
                    **{f"struct {name}": version.get(("struct", name), []) for name in structs}} for version in found]
    return bound, forced, structs, definitions


def merge_program(dirs, out_dir, tags, selector, kind="game", unions=()):
    """One program of the versions' trees merged into out_dir: the game's (game.h, ram.h, table.c; its sound/ left
    out) or the sound's (sound.h, tables.c). Its counts"""
    dirs, out_dir = [Path(folder) for folder in dirs], Path(out_dir)
    header = "ram.h" if kind == "game" else "sound.h"

    def read(path):
        return path.read_text(encoding="utf-8").splitlines()

    def write(path, lines):
        path.write_text("\n".join(lines) + "\n", encoding="utf-8", newline="\n")

    headers = [read(folder / header) for folder in dirs]
    bound, forced, structs, definitions = lists(headers, unions)
    out_dir.mkdir(parents=True, exist_ok=True)
    counts = merge_functions([str(folder) for folder in dirs], str(out_dir), tags, selector, bound, forced, structs,
                             definitions, skips=("sound",) if kind == "game" else (),
                             include="game.h" if kind == "game" else "sound.h")
    merged = merge_header(headers, bound, forced, structs, tags, unions)
    if kind == "game":
        write(out_dir / "ram.h", merged)
        write(out_dir / "game.h", merge_prototypes([read(folder / "game.h") for folder in dirs], out_dir, tags,
                                                    skips=("sound",)))
        write(out_dir / "table.c", merge_table([read(folder / "table.c") for folder in dirs], tags))
    else:
        write(out_dir / "sound.h", merge_prototypes([merged] + headers[1:], out_dir, tags))
        write(out_dir / "tables.c", merge_table([read(folder / "tables.c") for folder in dirs], tags, "sound"))
    counts.update({"addresses": len(bound), "forced": len(forced), "structures": len(structs)})
    return counts


def merge_trees(trees, out, tags, selector, unions=None):
    """Both programs of the versions' trees (the game's at the top, the sound's in sound/) into out"""
    unions = unions or {}
    for kind, folder in (("game", ""), ("sound", "sound")):
        counts = merge_program([Path(tree) / folder for tree in trees], Path(out) / folder, tags, selector, kind,
                               set(unions.get(kind, ())))
        print(f"{kind}: " + ", ".join(f"{key} {value}" for key, value in counts.items()))


def main(arguments):
    """SRC... OUT --tags TAG... --selector EXPRESSION [--union KIND:STRUCT]..., or the game's profile's: MERGED (the
    out), MERGE_VERSIONS ((set, tag, its tree), the base first, in the selector's order), MERGE_SELECTOR,
    MERGE_UNIONS"""
    if arguments and not arguments[0].startswith("--"):
        tags_at = arguments.index("--tags")
        paths = arguments[:tags_at]
        trees, out = paths[:-1], paths[-1]
        tags = arguments[tags_at + 1:tags_at + 1 + len(trees)]
        selector = arguments[arguments.index("--selector") + 1]
        unions = {}
        for index, argument in enumerate(arguments):
            if argument == "--union":
                kind, name = arguments[index + 1].split(":")
                unions.setdefault(kind, set()).add(name)
        merge_trees(trees, out, tags, selector, unions)
        return 0
    import game_profile
    versions = game_profile.MERGE_VERSIONS
    out = Path(arguments[arguments.index("--out") + 1]) if "--out" in arguments else game_profile.MERGED
    merge_trees([tree for _, _, tree in versions], out, [tag for _, tag, _ in versions], game_profile.MERGE_SELECTOR,
                getattr(game_profile, "MERGE_UNIONS", {}))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
