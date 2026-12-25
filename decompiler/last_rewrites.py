"""The game's own rewrites over the functions' last text (memory.TYPED_REWRITES), and the casts its places of the
data need (memory.RECORD_POINTER_CASTS)."""

import re


def apply(written, names, rewrites):
    """written: result_params.Written; each (function, pattern, replacement) must take something ("game.h": the
    prototypes, the static functions' among them). Returns how many places."""
    total, missing = 0, []
    for function, pattern, replacement in rewrites:
        found = 0
        if function == "game.h":
            written.header, found = re.subn(pattern, replacement, written.header)
        else:
            # ("*": any function)
            definition = re.compile(rf"^\w[^\n;]*\b{function if function != '*' else chr(92) + 'w+'}\([^;\n]*\)\n\{{",
                                    re.M)
            for entry, text in written.texts.items():
                if definition.search(text):
                    written.texts[entry], taken = re.subn(pattern, replacement, written.texts[entry])
                    found += taken
        if not found:
            missing.append(f"  {function}: nothing is {pattern}")
        total += found
    if missing:
        raise SystemExit("TYPED_REWRITES:\n" + "\n".join(missing))
    return total


def record_casts(texts):
    """A place in the data ((const uint8_t *)table + offset) handed to a variable declared a record's pointer gets
    that pointer's cast."""
    count = 0
    for entry, text in texts.items():
        records = dict((name, record) for record, name in re.findall(r"\bconst struct (\w+) \*(\w+) = NULL", text))
        for name, record in records.items():
            text, taken = re.subn(rf"^(\t+{name} = )(\(const uint8_t \*\)\w+_data\b[^;\n]*);$",
                                  rf"\1(const struct {record} *)(const void *)(\2);", text, flags=re.M)
            count += taken
        texts[entry] = text
    return count
