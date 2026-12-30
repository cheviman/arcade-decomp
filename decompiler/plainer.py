# license:BSD-3-Clause
# copyright-holders:Sebastian Toyos
"""
Name:        plainer.py
Description: the last passes over the C, each for one kind of what the CPU's ways left in it (the profile's PLAINER)
Version:     0.1.0
Created:     30-12-2026
Modified:    30-12-2026
Author:      Sebastian Toyos
"""
import importlib
import runpy
from pathlib import Path


def plainer_texts(texts, prototypes, parts, opened, names, rules):
    """The program's C and prototypes after each pass of 'names', a module of this package with
    tidy(texts, prototypes, parts, opened, said); 'said' is what the game's own file of rules for it holds"""
    for name in names:
        file = Path(rules) / f"{name}.py"
        said = runpy.run_path(str(file)) if file.exists() else {}
        texts, prototypes = importlib.import_module(f"decompiler.{name}").tidy(texts, prototypes, parts, opened, said)
    return texts, prototypes
