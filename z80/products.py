"""
Name:        products.py
Description: the sound program's C with the Z80's multiplication by shifts and adds written as the product it works out
             (memory.STATE_PRODUCTS)
Version:     0.1.0
Created:     13-12-2026
Modified:    13-12-2026
Author:      Sebastian Toyos

license:BSD-3-Clause

The Z80 has no multiplication: OutRunners' sound program multiplies H by E with eight rounds of ADD HL,HL and, where a
bit fell out of H, ADD HL,DE (multiply_bytes). The C writes each round:
    carry = (int16_t)value < 0;
    value = value * 2u;
    if (carry)
        value += factor;
after factor &= 0xFFu; value &= ~0xFFu; (the last round hands value back without the add when carry is 0). Those eight
rounds are the product of value's high byte by factor's low byte, which fits in the 16 bits: each round's sum stays below
the bits of the high byte still to come. A function of memory.STATE_PRODUCTS has to be exactly that, whatever its two
parameters are called, or the decompile stops. Its callers put the value in the high byte of a pair, as H is
(volume_product = (uint32_t)part->volume << 8; then volume_product = multiply_bytes(factor, volume_product);), and a
byte in the factor: each call has to be a statement of locals, factor a byte, and the value's local given that high
byte in the lines before it, in its block, with no other mention in between. Then the function takes two bytes and
returns their product, with the comment memory.STATE_PRODUCTS gives it, and each caller hands the byte itself, the
value's local only taking the product (volume_product = multiply_bytes(factor, part->volume);): the lines between may
give values to other plain locals only, and call and step nothing. The C without the original's time only
(memory.STATE_OWN).
"""
import re

from decompiler import memory
from decompiler.emit import comment_lines
from z80 import copies
from z80 import screens


def product_body(text):
    """(factor, value): the parameters of the function 'text', where it is the eight rounds; None otherwise."""
    match = screens.FUNCTION.match(text)
    if not match or match["returns"].strip() != "uint16_t":
        return None
    params = re.fullmatch(r"uint16_t (\w+), uint16_t (\w+)", match["params"])
    if not params:
        return None
    declarations, body = screens.split_body(match["body"])
    if declarations.strip() != "uint32_t carry = 0;":
        return None
    prelude = re.fullmatch(r"\t(\w+) &= 0xFFu;\n\t(\w+) &= ~0xFFu;\n(.*)", "\n".join(body), re.S)
    if not prelude or {prelude[1], prelude[2]} != {params[1], params[2]}:
        return None
    factor, value = prelude[1], prelude[2]
    round_text = (f"\tcarry = (int16_t){value} < 0;\n\t{value} = {value} * 2u;\n\tif (carry)\n\t\t{value} += {factor};\n")
    last = (f"\tcarry = (int16_t){value} < 0;\n\t{value} = {value} * 2u;\n\tif (carry == 0u)\n\t\treturn {value};\n"
            f"\t{value} += {factor};\n\treturn {value};")
    if prelude[3] != round_text * 7 + last:
        return None
    return factor, value


def caller(function, text, called, factor_first):
    """'text' with every call of 'called' (a function of STATE_PRODUCTS) handing it its value's byte itself."""
    stop = f"STATE_PRODUCTS: {function}'s call of {called}"
    match = screens.FUNCTION.match(text)
    declarations, lines = screens.split_body(match["body"])
    types = copies.types_of(match["params"], declarations)
    for number, line in enumerate(lines):
        if not re.search(rf"\b{called}\(", line):
            continue
        found = re.match(rf"^(\t*)(\w+) = {called}\((\w+), (\w+)\);$", line)
        factor, value = (found[3], found[4]) if found and factor_first else (found and found[4], found and found[3])
        if not found or types.get(factor) != "uint8_t" or found[2] != value or value not in screens.local_names(
                declarations):
            raise SystemExit(f"{stop} is not a statement handing it a byte and a local that takes the product")
        depth = len(found[1])
        before = number - 1
        while before >= 0 and not re.search(rf"\b{value}\b", lines[before]):
            if lines[before].strip() and screens.indent(lines[before]) < depth:
                break
            before -= 1
        given = before >= 0 and re.match(rf"^\t{{{depth}}}{value} = \(uint32_t\)(.+) << 8;$", lines[before])
        if not given:
            raise SystemExit(f"{stop} does not hand it {value} as the high byte given just before")
        # (the byte itself goes into the call, the local only taking the product: nothing in between may change what
        # it reads, so the lines between call nothing, step nothing and give values only to other plain locals)
        words = set(re.findall(r"[A-Za-z_]\w*", given[1]))
        for other in lines[before + 1:number]:
            target = re.match(r"^\t*([^=]*?) (?:[-+*/|&^]|<<|>>)?= ", other)
            if (re.search(r"\w\(|\+\+|--", other) or target and (not re.fullmatch(r"\w+", target[1])
                                                                  or target[1] in words)):
                raise SystemExit(f"{stop}: what it hands as the high byte may change before the call: {other.strip()}")
        lines[before] = None
        arguments = (factor, given[1]) if factor_first else (given[1], factor)
        lines[number] = f"{found[1]}{value} = {called}({arguments[0]}, {arguments[1]});"
    lines = [line for line in lines if line is not None]
    return text[:match.start("body")] + (declarations + "\n\n" if declarations else "") + "\n".join(lines) + "\n}\n"


def apply(texts, names):
    """Writes in 'texts' ({entry: C}) memory.STATE_PRODUCTS' functions as the products of two bytes, and their calls."""
    entries = {screens.MERGED.get(name, (name,))[0]: entry for entry, name in names.items()}
    for function, comment in sorted(memory.STATE_PRODUCTS.items()):
        if entries.get(function) not in texts:
            raise SystemExit(f"STATE_PRODUCTS: {function} is no function of the C")
        text = texts[entries[function]]
        params = product_body(text)
        if params is None:
            raise SystemExit(f"STATE_PRODUCTS: {function} is not the eight rounds of a multiplication by shifts and adds")
        factor, value = params
        match = screens.FUNCTION.match(text)
        texts[entries[function]] = ("\n".join(comment_lines(comment)) + "\n" + PROTOTYPE.format(
            function, *re.fullmatch(r"uint16_t (\w+), uint16_t (\w+)", match["params"]).groups())
            + f"\n{{\n\treturn (uint16_t)({value} * {factor});\n}}\n")
        for entry, other in texts.items():
            name = screens.FUNCTION.match(other)["name"]
            if name != function and re.search(rf"\b{function}\(", other.split("*/", 1)[-1]):
                texts[entry] = caller(name, other, function, match["params"].startswith(f"uint16_t {factor},"))


PROTOTYPE = "uint16_t {}(uint8_t {}, uint8_t {})"


def prototypes(lines):
    """sound.h's prototypes with memory.STATE_PRODUCTS' functions taking two bytes."""
    out = []
    for line in lines:
        for function in memory.STATE_PRODUCTS:
            found = re.match(rf"^uint16_t {function}\(uint16_t (\w+), uint16_t (\w+)\);$", line)
            if found:
                line = PROTOTYPE.format(function, found[1], found[2]) + ";"
        out.append(line)
    return out
