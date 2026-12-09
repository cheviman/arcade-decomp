# license:BSD-3-Clause
# copyright-holders:Sebastian Toyos
"""
Name:        threads.py
Description: runs the decompiler's pieces of work that do not depend on each other in threads
Version:     0.1.0
Created:     08-12-2026
Modified:    08-12-2026
Author:      Sebastian Toyos

A Python without the GIL (3.14t) runs threads at once. COUNT is how many (a CPU's decompiler sets it from
--threads); run(work, items) is [work(item) for item in items] in that many threads, with the results in the items'
order, so what comes out is the same with any number of them. Work that runs inside a thread of the pool runs its
own pieces in that thread, one after another: a thread that waited for others of the same pool could wait forever.
"""
import threading
from concurrent.futures import ThreadPoolExecutor

COUNT = 1    # threads (1: everything in the thread that asks)

_pool = None
_pool_size = 0
_lock = threading.Lock()
_inside = threading.local()    # (set in the pool's threads)


def _mark():
    _inside.pool = True


def run(work, items):
    """[work(item) for item in items], in COUNT threads"""
    global _pool, _pool_size
    items = list(items)
    if COUNT <= 1 or len(items) < 2 or getattr(_inside, "pool", False):
        return [work(item) for item in items]
    with _lock:
        if _pool is None or _pool_size != COUNT:
            if _pool is not None:
                _pool.shutdown()
            _pool = ThreadPoolExecutor(COUNT, initializer=_mark)
            _pool_size = COUNT
    return list(_pool.map(work, items))
