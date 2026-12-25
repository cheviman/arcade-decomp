"""
Name:        code_state.py
Description: memory.CODE_STATE: the state's handlers as their functions' numbers, what decompile.py writes for it
Version:     0.1.0
Created:     22-12-2026
Modified:    22-12-2026
Author:      Sebastian Toyos

The members of memory.CODE_ACCESSORS hold the function's number alone, and their setters tell the runtime where
(STRUCT_MEMBER_written: game/support.h). table.c lists the data's 32-bit code fields (game_code_fields) for the
loader to turn into numbers, and has a table of functions for each list of 16-bit offsets from a function
(NAME_handlers).
"""


def offset_lists(program, code_names):
    """{table: ['FUNCTION_x', ...]}: the described tables whose code field is a 16-bit offset from a function, one
    function for each record, in the records' order."""
    lists = {}
    for table, place, base, target in program.analysis.code_places:
        if base is not None:
            lists.setdefault(table, {})[place] = "FUNCTION_" + code_names[target]
    return {table: [words[place] for place in sorted(words)] for table, words in lists.items()}


def declarations(program, code_names):
    """The lines of game.h that declare the tables of offset_lists."""
    return [f"extern const uint32_t {name}_handlers[{len(words)}];"
            for name, words in sorted(offset_lists(program, code_names).items())]


def tables(program, code_names):
    """What table.c adds: the tables of offset_lists and the places of the data's 32-bit code fields."""
    text = ""
    for name, words in sorted(offset_lists(program, code_names).items()):
        text += (f"/* {name}: the function each record's offset leads to */\n"
                 f"const uint32_t {name}_handlers[{len(words)}] =\n{{\n"
                 + "".join(f"\t{word},\n" for word in words) + "};\n\n")
    fields = sorted({place for _, place, base, _ in program.analysis.code_places if base is None})
    return (text + "/* where the program's data holds a function, for the loader to put its number there */\n"
            "const uint32_t game_code_fields[] =\n{\n"
            + "".join(f"\t0x{place:06X}u,\n" for place in fields)
            + f"}};\n\nconst size_t game_code_field_count = {len(fields)};\n\n")


def offset_declaration(struct, member):
    """The line of game.h for offset_accessors."""
    return f"void {struct}_set_{member}_from_offset(struct {struct} *{struct}, uint32_t function, const void *offset);"


def offset_accessors(struct, member):
    """projection.c's setter of a handler the data gives as an offset from a function (CODE_STATE_OFFSET_SETTERS)."""
    return [f"/* a struct {struct}'s {member} from a record that gives it as an offset from a function: the offset the C",
            "   keeps is noted too, for the frame's image, where the original has the address added into it */",
            offset_declaration(struct, member)[:-1], "{",
            f"\t{struct}_set_{member}({struct}, function);",
            f"\t{struct}_{member}_offset_written(offset, function);",
            "}", ""]


def accessors(struct, member, setting=None):
    """projection.c's getter and setter of a member that holds a function's number."""
    return [f"/* the function a struct {struct}'s {member} leads to: its number, which the state holds (the",
            "   runtime is told where one is written, for the frame's image) */",
            f"uint32_t {struct}_{member}(const struct {struct} *{struct})", "{",
            f"\treturn {struct}->{member};", "}", "",
            f"void {struct}_set_{member}(struct {struct} *{struct}, uint32_t function)", "{",
            f"\t{struct}->{member} = function;",
            *written(struct, member, setting),
            "}", ""]


def written(struct, member, setting):
    """The end of a setter. With a member of its own for the number under 'setting' (CODE_STATE_APART), the bytes it
    had there are cleared, as the original's write overwrites them, and are the place the runtime is told of."""
    plain = f"\t{struct}_{member}_written(&{struct}->{member}, function);"
    if setting is None:
        return [plain]
    return [f"#if {setting}",
            f"\t{struct}->{member}_bytes = 0;",
            f"\t{struct}_{member}_written(&{struct}->{member}_bytes, function);",
            "#else", plain, "#endif"]
