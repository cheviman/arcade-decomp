"""
Name:        native_state.py
Description: the description of the host's struct (memory.HOST: the game's variables the C keeps in the host's
             memory, and the host parts of its records) that the runtime's state hash reads (memory.NATIVE_STATE_HASH)
Version:     0.1.0
Created:     18-12-2026
Modified:    18-12-2026
Author:      Sebastian Toyos

The scenarios compare the game's state frame by frame with references made from the game's own state: the work RAM's
struct as the C keeps it, and struct HOST (struct world in OutRunners). The runtime hashes struct HOST by what it holds,
not by its bytes, so that a run hashes the same as any other and a big-endian processor as a little-endian one: each
variable by its value (its width and how many), and the host parts by their links (which of the game's memories a
pointer points into and where; runtime/src/game.c). This module writes what the runtime cannot know of the struct:

    const struct world_value world_values[] = { { offsetof(struct world, NAME), WIDTH, COUNT }, ... };
    const size_t world_values_count = N;
    const size_t world_links_start = ...;    (past the last variable, at a pointer's alignment: the host parts)
    const size_t world_size = sizeof (struct world);

The variables are the struct's first members (memory.host_declaration writes them, the host parts after them)."""
from . import memory


def check():
    """Stops the decompile where the option cannot be taken: no host struct."""
    if memory.NATIVE_STATE_HASH and not memory.HOST:
        raise SystemExit("NATIVE_STATE_HASH: there is no struct HOST to describe (memory.HOST is None)")


def lines(named):
    """C lines of the description of struct HOST, after HOST_clear; none without the option."""
    if not memory.NATIVE_STATE_HASH:
        return []
    host = memory.HOST
    items = named.host_items()
    if not items:
        raise SystemExit(f"NATIVE_STATE_HASH: struct {host} has no variables to describe")
    out = [f"/* struct {host} for the state's hash (runtime/src/game.c): its variables by value, each one's place, the",
           "   width of one value and how many; from world_links_start on, its host parts (memory.NATIVE_STATE_HASH) */",
           f"const struct {host}_value {host}_values[] =", "{"]
    for item in items:
        count = item.count if item.indexed else 1
        out.append(f"\t{{ offsetof(struct {host}, {item.name}), {item.bits // 8}, {count} }},")
    last = items[-1].name
    out += ["};", f"const size_t {host}_values_count = {len(items)};",
            f"const size_t {host}_links_start = (offsetof(struct {host}, {last}) + sizeof (({'struct ' + host} *)0)->{last}"
            f" + sizeof (void *) - 1) / sizeof (void *) * sizeof (void *);",
            f"const size_t {host}_size = sizeof (struct {host});", ""]
    return out
