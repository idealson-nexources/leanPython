# The memory ends (RLIMIT_AS, no collection) while threads begin and end: `Thread.start` comes back, and MemoryError is raised in the code of the program.
# CPython 3.12 does not always do the first part: its `Thread.start` may wait for ever then. What is expected there was written by hand, the rest is what it says.
import gc
import itertools
import os
import resource
import sys
import threading

gc.disable()
threading.stack_size(1 << 20)


def last(tb):
    while tb.tb_next:
        tb = tb.tb_next
    return tb.tb_frame.f_code


def told(u):
    os.write(1, b"not in the program\n")
    os._exit(3)


seen = []
sys.unraisablehook = told
threading.excepthook = lambda a: seen.append((a.exc_type.__name__, last(a.exc_traceback)))


def child(what, f, *args):
    sys.stdout.flush()
    pid = os.fork()
    if not pid:
        now = int(open("/proc/self/statm").read().split()[0]) * resource.getpagesize()
        resource.setrlimit(resource.RLIMIT_AS, (now + (120 << 20), resource.getrlimit(resource.RLIMIT_AS)[1]))
        f(*args)
        sys.exit(0)
    print(what, os.waitstatus_to_exitcode(os.waitpid(pid, 0)[1]), flush=True)


def nothing():
    return 1


def many(size):
    hold = []
    try:
        while not seen:
            hold.append([[i] for i in range(size)])
            t = threading.Thread(target=nothing)
            t.start()
            t.join()
    except (MemoryError, RuntimeError):
        # in the main thread, or no room for a stack
        pass


# the target is a function in C, which never ends
def run(f, *args):
    t = threading.Thread(target=f, args=args)
    t.start()
    t.join()
    print(" ", [n for n, _ in seen], flush=True)


def fill():
    held = []
    while True:
        held.append([1])


for size in range(150, 250, 25):
    child("threads that begin", many, size)
child("list", run, list, itertools.count(10 ** 10))
child("set", run, set, itertools.count(10 ** 10))
child("a function of the program", run, fill)
