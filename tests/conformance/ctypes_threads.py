# Functions of Python that a thread of C calls, in a program that never had a thread of Python: whoever waits must let that thread come in.
import contextvars
import ctypes
import os
import signal
import sys
import threading
import time

signal.alarm(120)
libc = ctypes.CDLL(None, use_errno=True)
START = ctypes.CFUNCTYPE(ctypes.c_void_p, ctypes.c_void_p)
libc.pthread_create.argtypes = [ctypes.POINTER(ctypes.c_ulong), ctypes.c_void_p, START, ctypes.c_void_p]
libc.pthread_join.argtypes = [ctypes.c_ulong, ctypes.c_void_p]
main = threading.get_ident()


def start(f, arg=None):
    t = ctypes.c_ulong()
    assert libc.pthread_create(ctypes.byref(t), None, f, arg) == 0
    return t


def join(*ts):
    for t in ts:
        assert libc.pthread_join(t, None) == 0


# who waits: a call of ctypes, a sleep, a read, a lock, a loop that never waits
@START
def simple(arg):
    said.append((arg, threading.get_ident() != main))


said = []
join(start(simple, 7))
print("join", said)
for name in "sleep", "loop":
    said = []
    t = start(simple, 8)
    while not said:
        if name == "sleep":
            time.sleep(0.001)
    print(name, said)
    join(t)


@START
def write(arg):
    os.write(arg, b"from C")


r, w = os.pipe()
t = start(write, w)
print("read", os.read(r, 100))
join(t)
lock = threading.Lock()
lock.acquire()


@START
def unlock(arg):
    lock.release()


t = start(unlock)
lock.acquire()
print("lock")
join(t)

# such a thread begins with nothing of the one that ran before it, and leaves nothing
var = contextvars.ContextVar("var", default="default")
local = threading.local()


# threads that C creates have 512 KB of stack on macOS
DEPTH = 300 if sys.platform == "darwin" else 800
def level(n):
    return 0 if n == 0 else 1 + level(n - 1)


@START
def fresh(arg):
    seen.append((var.get(), sys.exc_info(), sys._getframe().f_back, hasattr(local, "x"), level(DEPTH) == DEPTH))
    var.set("theirs")
    local.x = "theirs"
    ctypes.set_errno(5)
    time.sleep(0.001)
    seen.append((var.get(), local.x, ctypes.get_errno()))


def deep(n):
    return join(start(fresh)) if n == 0 else deep(n - 1)


seen = []
var.set("ours")
local.x = "ours"
ctypes.set_errno(3)
try:
    raise ValueError("handled here")
except ValueError:
    deep(500)
    deep(0)
    print(repr(sys.exc_info()[1]), var.get(), local.x, ctypes.get_errno(), sys._getframe().f_back)
for s in seen:
    print(s)


# an exception ends in the hook
@START
def wrong(arg):
    raise KeyError(arg)


sys.unraisablehook = lambda u: print("unraisable", repr(u.exc_value), u.err_msg)
join(start(wrong, 3))

# several at once, which take turns
total = 0


@START
def add(arg):
    global total
    for i in range(300):
        with lock:
            total += arg
        if i % 50 == 0:
            time.sleep(0)


lock.release()
sys.setswitchinterval(1e-5)
join(*[start(add, k) for k in range(1, 9)])
print("total", total)

# a thread of C that comes in from within `qsort`, called by another one
COMPARE = ctypes.CFUNCTYPE(ctypes.c_int, ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int))


@COMPARE
def compare(a, b):
    return a[0] - b[0]


@START
def sort(arg):
    numbers = (ctypes.c_int * 60)(*[(i * 37 + arg) % 61 for i in range(60)])
    libc.qsort(numbers, 60, 4, compare)
    ordered.append(list(numbers) == sorted(numbers))


ordered = []
join(*[start(sort, k) for k in range(1, 5)])
print("sorted", ordered)
sys.stdout.flush()

# the child of a fork, where there is one thread again
pid = os.fork()
if pid == 0:
    said = []
    join(start(simple, 9))
    print("child", said, flush=True)
    os._exit(0)
print("status", os.waitpid(pid, 0)[1])
