"""LeanPython only: what may happen to a lock between its release and the moment when the thread that it was handed to runs. The share of a thread is made long, so
that this moment lasts as long as wanted. In CPython the thread that waits takes the lock at once or a little later: there these cases are races."""
import os, subprocess, sys, threading, time
import _xxsubinterpreters as xi

sys.setswitchinterval(100)
good = True


def check(name, ok):
    global good
    good &= bool(ok)
    print("good" if ok else "WRONG", name, flush=True)


def handed(make, body=lambda lock: lock.acquire(), n=1):
    """A lock on its way to a thread: that thread runs `body` once this one gives its turn."""
    lock, out = make(), []
    lock.acquire()
    ts = [threading.Thread(target=lambda: out.append(body(lock)), daemon=True) for _ in range(n)]
    for t in ts: t.start()
    time.sleep(0.02)
    lock.release()
    return lock, ts, out


def reuse(lock, t=5):
    if not lock.acquire(timeout=t): return False
    lock.release()
    return True


def once(lock):
    with lock: return True


for make in threading.Lock, threading.RLock:
    n = make.__name__
    lock, ts, out = handed(make, once)
    text, taken, refused = repr(lock), lock.acquire(False), make is threading.Lock  # nothing is written before all is seen: that gives the turn
    if not refused:
        try: lock.release()
        except RuntimeError: refused = not lock._is_owned()
    # who asks is told that it is free, as in CPython until the new owner runs (`onWay`, VM/Lib/Thread.lean), but nobody else gets it, and it is not released twice
    check(f"{n}: said free, given to nobody else", "unlocked" in text and not taken and refused and out == [])
    if make is threading.RLock: check(f"{n}: no owner yet", "owner=0 count=0" in text)
    ts[0].join(5)
    check(f"{n}: had", out == [True] and reuse(lock))

    # a time limit that ends while the lock is on its way: it was had in time
    lock, ts, out = handed(make, lambda l: (l.acquire(timeout=0.05), l.release()))
    end = time.monotonic() + 0.1
    while time.monotonic() < end: pass
    ts[0].join(5)
    check(f"{n}: limit", out == [(True, None)] and reuse(lock))

    # fork
    lock, ts, out = handed(make, once, 3)
    pid = os.fork()
    if not pid: os._exit(0 if reuse(lock) and reuse(lock) else 1)
    check(f"{n}: child of a fork", os.waitpid(pid, 0)[1] == 0)
    for t in ts: t.join(5)
    check(f"{n}: its parent", out == [True] * 3 and reuse(lock))

    # made new, and taken here: the thread that it was for has had it, and does not touch it
    lock, ts, out = handed(make)
    lock._at_fork_reinit()
    check(f"{n}: made new", lock.acquire(False))
    ts[0].join(5)
    check(f"{n}: made new, state", out == [True] and "unlocked" not in repr(lock) and (make is threading.Lock or lock._is_owned()))
    lock.release()
    check(f"{n}: made new, free", reuse(lock))

# released again before its new owner runs: refused, and that owner has it all the same; released once it ran, for the next one
lock, ts, out = handed(threading.Lock)
try: lock.release(); x = False
except RuntimeError: x = True
ts[0].join(5)
check("Lock: released twice", x and out == [True] and lock.locked())
lock.release()
lock, ts, out = handed(threading.Lock, n=2)
while not out: time.sleep(0.001)
x = lock.locked(); lock.release()
for t in ts: t.join(5)
check("Lock: two owners in a row", x and out == [True, True] and lock.locked())

# `_release_save`, `_acquire_restore`: the count comes back
lock, ts, out = handed(threading.RLock, lambda l: (l._acquire_restore((3, threading.get_ident())), l._recursion_count(), l._is_owned(), l.release(), l.release(), l.release()))
ts[0].join(5)
check("RLock: count", out == [(None, 3, True, None, None, None)] and reuse(lock))
lock, ts, out = handed(threading.RLock, lambda l: l._acquire_restore((3, threading.get_ident())))
state = lock._release_save()
ts[0].join(5)
check("RLock: saved by another", state == (1, ts[0].ident) and "unlocked" in repr(lock) and reuse(lock))

# a daemon that stops at the end of the program, with a lock on its way to it
for make in "Lock", "RLock":
    r = subprocess.run([sys.executable, "-c", f"""
import sys, threading, time, os
sys.setswitchinterval(100)
lock = threading.{make}(); lock.acquire()
class Last:
    def __del__(self, w=os.write):
        w(1, b'had' if lock.acquire(timeout=5) else b'lost')
keep = Last()
for _ in range(2): threading.Thread(target=lock.acquire, daemon=True).start()
time.sleep(0.02)
lock.release()
sys.exit(0)
"""], capture_output=True, timeout=60)
    check(f"{make}: end of the program", r.stdout == b"had" and not r.returncode and not r.stderr)

# threads of another interpreter, while a lock of this one is on its way
i = xi.create()
lock, ts, out = handed(threading.Lock, once)
xi.run_string(i, """if 1:
    import threading, time
    l = threading.Lock(); n = [0]; stop = []
    def f():
        for _ in range(20):
            with l: n[0] += 1; time.sleep(0.0005)
    ts = [threading.Thread(target=f) for _ in range(4)]
    for t in ts: t.start()
    for t in ts: t.join()
    assert n == [80] and l.acquire(False)
""")
xi.destroy(i)
ts[0].join(5)
check("interpreters", out == [True] and reuse(lock))
sys.exit(not good)
