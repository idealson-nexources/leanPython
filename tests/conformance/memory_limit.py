# What a server that limits its addresses (RLIMIT_AS) does: threads and big blocks, and then what the system refuses.
import os
import resource
import subprocess
import sys
import tempfile
import threading

MB = 1 << 20
KIND = resource.RLIMIT_AS


def refused(what, f):
    try:
        r = f()
    except MemoryError as e:
        print(what, "MemoryError", e.args)
    except Exception as e:
        print(what, type(e).__name__, e)
    else:
        print(what, "done", type(r).__name__, len(r))


def server():
    before = resource.getrlimit(KIND)
    resource.setrlimit(KIND, (2560 * MB, before[1]))
    print(resource.getrlimit(KIND) == (2560 * MB, before[1]))
    blocks = [bytearray(MB) for _ in range(300)]
    ev = threading.Event()
    seen = []

    def work(i):
        kept = [str(k) for k in range(20000)]
        seen.append((i, len(kept)))
        ev.wait()

    ts = [threading.Thread(target=work, args=(i,)) for i in range(10)]
    for t in ts:
        t.start()
    ev.set()
    for t in ts:
        t.join()
    print(sorted(seen), len(blocks))
    for turn in range(2):
        refused("bytearray", lambda: bytearray(4 << 30))
        refused("bytes", lambda: bytes(4 << 30))
        refused("bytes *", lambda: b"ab" * (2 << 30))
        refused("bytearray *", lambda: bytearray(b"ab") * (2 << 30))
        refused("str *", lambda: "ab" * (2 << 30))
        refused("list *", lambda: [0] * (1 << 30))
        refused("tuple *", lambda: (0,) * (1 << 30))
        refused("list(range)", lambda: list(range(1 << 30)))
        refused("ljust", lambda: "a".ljust(4 << 30))
        refused("zfill", lambda: b"a".zfill(4 << 30))
        refused("os.read", lambda: os.read(0, 4 << 30))
    with tempfile.NamedTemporaryFile() as f:
        f.truncate(4 << 30)
        refused("read", lambda: open(f.name, "rb").read())
        refused("read(n)", lambda: open(f.name, "rb").read(3 << 30))
        refused("raw read", lambda: open(f.name, "rb", 0).read())
        refused("text read", lambda: open(f.name, encoding="latin-1").read())
    try:
        1 << (1 << 36)
    except (MemoryError, OverflowError) as e:
        print("int")
    # what fits is given, again and again
    for _ in range(2):
        b = bytearray(600 * MB)
        del b
    b = bytes(300 * MB)
    print(len(b))
    del b
    print(len(b"ab" * (100 * MB)), len([None] * (20 * MB)))


def fill():
    # small objects, until there is no memory left: 150 MB more than now
    with open("/proc/self/statm") as f:
        now = int(f.read().split()[0]) * resource.getpagesize()
    resource.setrlimit(KIND, (now + 150 * MB, resource.getrlimit(KIND)[1]))
    for kind in ("lists", "text", "dict", "one list", "comprehension"):
        kept = []
        n = 0
        try:
            if kind == "lists":
                while True:
                    kept.append([n])
                    n += 1
            elif kind == "text":
                while True:
                    kept.append("%d" % n * 10)
                    n += 1
            elif kind == "dict":
                while True:
                    kept.append({n: n})
                    n += 1
            elif kind == "one list":
                while True:
                    kept.append(None)
                    n += 1
            else:
                kept = [None for _ in iter(int, 1)]
        except MemoryError as e:
            kept = None
            print(kind, type(e).__name__, n > 100000 or kind == "comprehension")
    print(sum([i for i in range(1000)]))


def large():
    """Large numbers that ask for no memory."""
    n = sys.maxsize
    print(slice(-2**100, 2**100).indices(n), slice(None, None, -1).indices(n))
    print(range(n)[1:], range(2**70)[::2], range(n)[:n][-1] == n - 1)
    print("abc"[0:n], [1, 2][-n:n], (1, 2)[-n:], b"abc"[1:n], memoryview(b"abc")[1:n].tolist())


def threads():
    resource.setrlimit(KIND, (1024 * MB, resource.getrlimit(KIND)[1]))
    threading.stack_size(128 * MB)
    ev = threading.Event()
    ts = []
    try:
        while len(ts) < 100:
            t = threading.Thread(target=ev.wait)
            t.start()
            ts.append(t)
    except RuntimeError as e:
        print(e, 1 < len(ts) < 9)
    print(threading.active_count() == len(ts) + 1)
    ev.set()
    for t in ts:
        t.join()
    t = threading.Thread(target=print, args=("again",))
    t.start()
    t.join()
    print(threading.active_count())


def children():
    # the limit is kept by those started from here
    resource.setrlimit(KIND, (2560 * MB, 2560 * MB))
    out = subprocess.run([sys.executable, "-c", "import resource, threading; print(resource.getrlimit(resource.RLIMIT_AS)); "
                          "t = threading.Thread(target=print, args=('thread',)); t.start(); t.join()"], capture_output=True, text=True)
    print(out.returncode, repr(out.stdout), repr(out.stderr))
    sys.stdout.flush()
    pid = os.fork()
    if not pid:
        refused("child", lambda: bytearray(4 << 30))
        sys.stdout.flush()
        os._exit(7)
    print(os.waitstatus_to_exitcode(os.waitpid(pid, 0)[1]))


if len(sys.argv) > 1:
    globals()[sys.argv[1]]()
else:
    for name in ("server", "fill", "large", "threads", "children"):
        r = subprocess.run([sys.executable, __file__, name], capture_output=True, text=True)
        print("--", name, r.returncode)
        print(r.stdout + r.stderr[-2000:], end="")
