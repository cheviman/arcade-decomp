"""
Name:        scoped.py
Description: what the work on one function keeps in a module for itself, apart for each function and thread,
             and the threads that work on functions side by side
Version:     0.1.0
Created:     09-12-2026
Modified:    09-12-2026
Author:      Sebastian Toyos

A decompiler's per-function stages (the data flow's clean-up, the structurer, the C writer, the checks that
walk the trees) have no function depending on another's result but for a few things the modules keep for
the function being worked on: the names a loop was given in the tree being done (gotos.fresh_names), the
accesses the C printer has said are inside a field (cprint.INSIDE, WIDE), the modes the structurer is run in
(structure.structure). To run functions on threads, each has its own:

- Set and Dict are a module's set and dict. With no function open they are one, as they were; inside
  function() they are the open function's own, empty at its start, and what one thread puts in them the
  others do not see.
- Gate lets many calls in together, or one alone: the structurer's calls that leave its modes as they are
  go side by side, one that changes them (and puts them back when it is done) has the module to itself.
- run() is the list comprehension on threads, its results in the order of the items.

With one thread nothing here is on: functions are worked on one after the other, the module state is the
module's, as it was before any of this.
"""
import concurrent.futures
import contextlib
import threading

STACK = 64 * 1024 * 1024    # of each thread's stack: trees nested thousands deep are walked (more than the main thread's)

_here = threading.local()   # .values: the open function's own state, {the Set or Dict: its content}; None outside


def active():
    """True inside function(): the module state the Sets and Dicts hold is the open function's own."""
    return getattr(_here, "values", None) is not None


@contextlib.contextmanager
def function():
    """The work on one function: the Sets and Dicts start empty for it and are the thread's own until it is
    done; whatever they held outside (a function open around this one included) is back after."""
    before = getattr(_here, "values", None)
    _here.values = {}
    try:
        yield
    finally:
        _here.values = before


class Set:
    """A module's set that the function being worked on fills for itself (see the top). Of a set, the
    methods the decompiler uses."""

    def __init__(self):
        self.shared = set()

    def mine(self):
        values = getattr(_here, "values", None)
        if values is None:
            return self.shared
        found = values.get(self)
        if found is None:
            found = values[self] = set()
        return found

    def add(self, item):
        self.mine().add(item)

    def discard(self, item):
        self.mine().discard(item)

    def update(self, items):
        self.mine().update(items)

    def clear(self):
        self.mine().clear()

    def __contains__(self, item):
        return item in self.mine()

    def __iter__(self):
        return iter(self.mine())

    def __len__(self):
        return len(self.mine())


class Dict:
    """A module's dict that the function being worked on fills for itself (see the top). Of a dict, the
    methods the decompiler uses."""

    def __init__(self):
        self.shared = {}

    def mine(self):
        values = getattr(_here, "values", None)
        if values is None:
            return self.shared
        found = values.get(self)
        if found is None:
            found = values[self] = {}
        return found

    def get(self, key, default=None):
        return self.mine().get(key, default)

    def setdefault(self, key, default=None):
        return self.mine().setdefault(key, default)

    def update(self, *arguments, **named):
        self.mine().update(*arguments, **named)

    def clear(self):
        self.mine().clear()

    def items(self):
        return self.mine().items()

    def __getitem__(self, key):
        return self.mine()[key]

    def __setitem__(self, key, value):
        self.mine()[key] = value

    def __contains__(self, key):
        return key in self.mine()

    def __iter__(self):
        return iter(self.mine())

    def __len__(self):
        return len(self.mine())


class Gate:
    """Many in together, or one alone. A call that changes what the others read (and puts it back) is
    alone(): it waits for those inside to go out, and nobody comes in until it is out. The others are
    together()."""

    def __init__(self):
        self.condition = threading.Condition()
        self.inside = 0         # the calls together() that are in
        self.waiting = 0        # the calls alone() that wait for them to go out
        self.held = False       # one alone() is in

    @contextlib.contextmanager
    def together(self):
        with self.condition:
            while self.held or self.waiting:
                self.condition.wait()
            self.inside += 1
        try:
            yield
        finally:
            with self.condition:
                self.inside -= 1
                self.condition.notify_all()

    @contextlib.contextmanager
    def alone(self):
        with self.condition:
            self.waiting += 1
            while self.held or self.inside:
                self.condition.wait()
            self.waiting -= 1
            self.held = True
        try:
            yield
        finally:
            with self.condition:
                self.held = False
                self.condition.notify_all()


class Pool:
    """The threads of run(), kept for as many calls of map() as it takes (a loop that goes through the functions
    again and again: the data flow's rounds). With one thread, nothing is started and map() is the list
    comprehension."""

    def __init__(self, threads=1):
        self.threads = threads
        self.pool = None
        self.size = None

    def __enter__(self):
        if self.threads > 1:
            self.size = threading.stack_size(STACK)
            self.pool = concurrent.futures.ThreadPoolExecutor(max_workers=self.threads)
        return self

    def __exit__(self, kind, problem, trace):
        if self.pool is not None:
            self.pool.shutdown(wait=True, cancel_futures=problem is not None)
            threading.stack_size(self.size)
            self.pool = None
        return False

    def map(self, work, items):
        """[work(item) for item in items], on the threads, each item as its own function() (the module state of
        the Sets and Dicts apart); the results in the order of the items, whatever order the work finishes in.
        The first of the items to fail raises."""
        items = list(items)
        if self.pool is None or len(items) <= 1:
            return [work(item) for item in items]

        def one(item):
            with function():
                return work(item)
        futures = [self.pool.submit(one, item) for item in items]
        try:
            return [future.result() for future in futures]
        except BaseException:
            for future in futures:
                future.cancel()
            raise


def run(items, work, threads=1):
    """[work(item) for item in items], the items on 'threads' threads at once, each as its own function()
    (module state of the Sets and Dicts apart); the results in the order of the items, whatever order the
    work finishes in. With one thread, here, one after the other and with no function open: as ever. The first
    of the items to fail raises, and the items not started are left."""
    with Pool(threads) as pool:
        return pool.map(work, items)
