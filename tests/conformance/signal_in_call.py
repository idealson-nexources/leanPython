# A signal that comes while C code runs is answered when the call ends, in the block of the call.
import io
import os
import signal
import threading


def handler(*args):
    1 / 0


class Block:
    def __enter__(self):
        return self

    def __exit__(self, kind, value, tb):
        print("left with", kind and kind.__name__, end="; ")
        return True


def plain(fn, a):
    with Block():
        fn(a)


def star(fn, *a):
    with Block():
        fn(*a)


def both(fn, *a, **k):
    with Block():
        fn(*a, **k)


def method(fn, a):
    raw = fn.__self__
    with Block():
        raw.write(a)


def nested(fn, *a):
    with Block():
        return [fn(*a)]


def run(f):
    r, w = os.pipe()
    raw = io.open(w, "wb", buffering=0)
    # the signal ends a write that has given a part to the pipe
    reader = threading.Thread(target=os.read, args=(r, 1))
    signal.pthread_sigmask(signal.SIG_BLOCK, [signal.SIGALRM])
    reader.start()
    signal.pthread_sigmask(signal.SIG_UNBLOCK, [signal.SIGALRM])
    signal.setitimer(signal.ITIMER_REAL, 0.2)
    try:
        f(raw.write, b"xy" * (2 * 1024 * 1024))
    except ZeroDivisionError:
        print("too late", end="")
    reader.join()
    os.close(r)
    raw.close()
    print(f.__name__)


signal.signal(signal.SIGALRM, handler)
functions = plain, star, both, method, nested
for f in functions:
    run(f)
# the code whose instructions somebody looks at
import dis
print(len(list(dis.get_instructions(star, adaptive=True))) > 10)
for f in functions:
    f = type(f)(f.__code__, globals(), f.__name__)
    run(f)
