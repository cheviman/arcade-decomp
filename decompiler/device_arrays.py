"""Fields of the state that are arrays of places of devices (memory.DEVICE_FIELD_ARRAYS, step 9, v9i).

memory.DEVICE_FIELDS takes a single 32-bit field. An object family's field that is an array of 32-bit values, each of
which holds a device's place (OutRunners' road_tiles_change: source_pages[4] and target_pages[4], the tile pages it
copies from and to), is an entry of DEVICE_FIELD_ARRAYS, "object.family.member" -> the elements kind of the pointers
the code walks it with (symbols.txt's elements: tile_page_places), or None. Each element is then what a field of
DEVICE_FIELDS is (device_places.py: a store into it stores a place, a load of it is read where a place is, and
DEVICE_CALL_FIELDS may give its devices), and so is each value a pointer of that kind reaches; the projection converts
each element (object_devices). An entry that is no array of 32-bit values of an object family's, one that holds a link
already, a kind that is no elements kind of 32-bit values or that two entries name, and an entry or a kind no access
of a function reaches stop the decompile."""
from . import memory
from . import pointers

kinds = {}      # elements kind -> the entry of DEVICE_FIELD_ARRAYS its values are
starts = {}     # entry -> (owner, the array's first offset)
reached = set()     # entries and kinds an access of a function was taken as: check_used's guard


def register(emitter):
    """Adds every element of DEVICE_FIELD_ARRAYS' arrays to emitter.device_fields, (object.family, offset) -> the entry
    (decompile.py, after DEVICE_FIELDS, whose own guards come first)."""
    if memory.DEVICE_FIELD_ARRAYS and not (memory.DEVICE_PLACES and memory.DEVICES and memory.HOST
                                           and memory.CODE_FIELDS and memory.ROM_FIELDS):
        raise SystemExit("DEVICE_FIELD_ARRAYS: the C keeps a device's place with DEVICE_PLACES and DEVICES, and the "
                         "projection that puts the addresses back is HOST's, by an object's family (CODE_FIELDS, "
                         "ROM_FIELDS)")
    for entry, kind in sorted(memory.DEVICE_FIELD_ARRAYS.items()):
        parts = entry.split(".")
        if len(parts) != 3 or parts[0] != "object":
            raise SystemExit(f"DEVICE_FIELD_ARRAYS: {entry} is no object.family.member")
        family, member = parts[1:]
        scoped = emitter.layouts.scoped.get("object", {}).get(family, {})
        start = next((place for place, (name, _bits, _signed) in scoped.items() if name == member), None)
        array = pointers.SCOPED_ARRAYS.get(("object", family, start)) if start is not None else None
        if array is None or start % 4 or array[0] != 32:
            raise SystemExit(f"DEVICE_FIELD_ARRAYS: {entry} is no array of 32-bit values of object family {family}")
        target = pointers.SCOPED_TARGETS.get(("object", family, start))
        if target is not None and target[0] != "io" or entry in memory.ROM_FIELDS | memory.RAM_FIELDS \
                or entry in memory.DEVICE_FIELDS:
            raise SystemExit(f"DEVICE_FIELD_ARRAYS: {entry} holds a link already")
        for index in range(array[1]):
            emitter.device_fields[(f"object.{family}", start + 4 * index)] = entry
        starts[entry] = (f"object.{family}", start)
        if kind is None:
            continue
        if pointers.ELEMENTS.get(kind) not in ("u32", "s32"):
            raise SystemExit(f"DEVICE_FIELD_ARRAYS: {entry}: {kind} is no elements kind of 32-bit values")
        if kinds.setdefault(kind, entry) != entry and memory.DEVICE_CALL_FIELDS.get(kinds[kind]) \
                != memory.DEVICE_CALL_FIELDS.get(entry):
            raise SystemExit(f"DEVICE_FIELD_ARRAYS: {kind} walks {kinds[kind]} and {entry}, whose devices "
                             "(DEVICE_CALL_FIELDS) differ")


def entry_of(field, entry):
    """The entry of DEVICE_FIELDS or DEVICE_FIELD_ARRAYS an access whose note is 'field' (pointers.py's) is: 'entry',
    the one device_places.Places.device_field found by the field, or the one whose elements kind a pointer it is made
    through has; None for any other."""
    if entry is not None:
        if entry in memory.DEVICE_FIELD_ARRAYS:
            reached.add(entry)
        return entry
    if not field or field[0] not in kinds:
        return None
    reached.add(field[0])
    return kinds[field[0]]


def member(entry, owner, offset):
    """The member text of the element of 'entry' at 'offset' of 'owner' (the projection's object_devices):
    source_pages[2]."""
    first_owner, start = starts[entry]
    assert owner == first_owner
    return f"{entry.split('.')[2]}[{(offset - start) // 4}]"


def check_options():
    """Stops where memory.DEVICE_FIELD_ARRAYS is not what it says (decompile.py, before the C)."""
    for entry, kind in memory.DEVICE_FIELD_ARRAYS.items():
        if not isinstance(entry, str) or kind is not None and not isinstance(kind, str):
            raise SystemExit(f"DEVICE_FIELD_ARRAYS: {entry!r} -> {kind!r} is no entry and elements kind")


def check_used():
    """Stops where an entry of DEVICE_FIELD_ARRAYS, or its elements kind, is reached by no access of a function."""
    missing = sorted(entry for entry in memory.DEVICE_FIELD_ARRAYS if entry not in reached) + sorted(
        kind for kind in kinds if kind not in reached)
    if missing:
        raise SystemExit(f"DEVICE_FIELD_ARRAYS: no function reaches {', '.join(missing)}")
