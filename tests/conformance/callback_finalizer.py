# A finalizer calls C, which calls Python back: the thread keeps the lock all the time. When it gave it back, two threads ran at once, and
# what they had of their own was lost: here the lock that Thread.join() waits for.
import ctypes, sqlite3, sys, threading, weakref

F = ctypes.CFUNCTYPE(None, ctypes.c_void_p)
seen = []
FREE = F(lambda p: seen.append(p))
api = ctypes.pythonapi
index = api.PyUnstable_Eval_RequestCodeExtraIndex(FREE)
Set = api.PyUnstable_Code_SetExtra
Set.argtypes = (ctypes.py_object, ctypes.c_ssize_t, ctypes.c_void_p)
Set.restype = ctypes.c_int


class Drop(threading.Thread):
    """Drops what it was given, then goes on for a while."""
    def __init__(self, what):
        super().__init__()
        self.what = what
        self.left = 0

    def run(self):
        del self.what
        for i in range(2000):
            self.left += 1


def code(n):
    f = eval('lambda: 42')
    assert Set(f.__code__, index, n) == 0
    return f


class Called:
    """Its finalizer calls C, which calls back."""
    def __init__(self, n):
        self.n = n

    def __del__(self):
        CALL(self.n)


CALL = F(lambda p: seen.append(p))


class Database:
    """Its finalizer closes a database, which calls back for each function that it forgets."""
    def __init__(self, n):
        self.db = sqlite3.connect(':memory:', check_same_thread=False)
        f = lambda x: x + n
        self.db.create_function('f', 1, f)
        weakref.finalize(f, seen.append, n)

    def __del__(self):
        self.db.close()


sys.setswitchinterval(1e-4)
for make in code, Called, Database:
    seen.clear()
    for start in range(1, 40, 4):
        ts = [Drop(make(n)) for n in range(start, start + 4)]
        for t in ts: t.start()
        for t in ts: t.join(60)
        assert not any(t.is_alive() for t in ts), 'a thread never ends for join()'
        assert all(t.left == 2000 for t in ts)
    print(make.__name__, sorted(seen) == list(range(1, 41)))
