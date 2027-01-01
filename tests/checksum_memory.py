"""The program of `LeanPythonTest/TextCall.lean` (`docs/text-loop.md`) where the memory is short: what it gives, around the sizes where the interpreter asks for room.

  checksum_memory.py        runs itself once for each limit; Linux

For a text of n ASCII digits leanPython asks for n - 1 bytes, then for 4 (n - 1), each from 2 MB on. When the system says no, the allocator is asked: it may have what the program let go of.
So the addresses are limited to what the process has, and blocks of 2.2 MB are taken until one is refused. Then:
  none   all are held: nothing above 2 MB may be had
  one    one is let go of: for 2097154 digits the first question is granted, and the second, for 8 MB, is not
  both   no limit
CPython asks nothing beforehand and needs less: it may give the number where leanPython raises. What neither may do is to give another number, or to raise another exception.
"""
import subprocess, sys

def checksum(s):
    a = b = 0
    c = s[-2::-1]
    for i, d in enumerate(c):
        if i % 2 == 0: b += int(d)
        else: a += int(d)
    total = b * 3 + a
    return (10 - total % 10) % 10

SIZES = 2, 18, 524289, 524290, 2097153, 2097154
BLOCK = 2200000
# by the two questions: does each size get a number?
WANTED = {"none": (1, 1, 1, 0, 0, 0), "one": (1, 1, 1, 1, 0, 0), "both": (1, 1, 1, 1, 1, 1)}

def child(room):
    import resource
    texts = [("7031945268" * (n // 10 + 1))[:n] for n in SIZES]
    right = [(10 - (3 * sum(map(int, t[-2::-2])) + sum(map(int, t[-3::-2]))) % 10) % 10 for t in texts]
    checksum(texts[0])
    held = []
    if room != "both":
        size = int(open("/proc/self/statm").read().split()[0]) * 4096
        resource.setrlimit(resource.RLIMIT_AS, (size, resource.RLIM_INFINITY))
        try:
            while True: held.append(bytes(BLOCK))
        except MemoryError: pass
        if room == "one" and held: held.pop()
    out, again = [], []
    for t, r in zip(texts, right):
        try: z = checksum(t)
        except BaseException as e: out.append("MemoryError" if type(e) is MemoryError and not e.args else repr(e))
        else: out.append("right" if type(z) is int and z == r else f"{z} and not {r}")
        # a refusal leaves the interpreter as it was
        again.append(checksum(texts[1]) == right[1])
    held.clear()
    resource.setrlimit(resource.RLIMIT_AS, (resource.RLIM_INFINITY, resource.RLIM_INFINITY))
    after = [checksum(t) for t in texts] == right
    print(*out, all(again), after)

if len(sys.argv) > 1: child(sys.argv[1])
else:
    ours, bad = "leanpython" in sys.executable.lower(), 0
    for room in WANTED:
        p = subprocess.run([sys.executable, __file__, room], capture_output=True, text=True)
        got = p.stdout.split(); wanted = ["right" if x else "MemoryError" for x in WANTED[room]] + ["True", "True"]
        ok = not p.returncode and (got == wanted if ours else len(got) == 8 and set(got[:6]) <= {"right", "MemoryError"} and got[6:] == ["True", "True"])
        bad += not ok
        print(room, "ok" if ok else f"wanted {wanted}", *got, p.stderr[-300:])
    sys.exit(bad > 0)
