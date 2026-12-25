"""What fills the memory of a program that runs on LeanPython.

  from a program:   import sys; sys.path.insert(0, ".../tests/speed/census"); import census; census.dump("DIR")
  then, with any Python 3:   python3 census.py DIR

`dump` stops the program for some seconds and writes about as much as it holds (put DIR on a disk or on /dev/shm that has the room); it changes nothing. It needs gcc and nm, and the
report g++. The tables: what blocks belong to, compiled code, texts that are there twice, dicts, arrays not filled, instances by class, blocks that are not identified, the heaps of
malloc (views that C has of objects, extension modules), pages of the process. tests/odoo/drive.sh does it for Odoo's server with CENSUS=1.

`types.txt` holds the structures of Lean, by hand: after a change of Value.lean, Code.lean or Tree.lean, look at "MISMATCHES" at the end, and at `recognize` in report.cpp.
"""
import ctypes, os, pathlib, re, subprocess, sys

HERE = pathlib.Path(__file__).resolve().parent
BUILD = pathlib.Path(os.environ.get("SPEED_DIR", HERE.parents[2] / ".lake/speed")).absolute() / "census"


def built(name, src, *cmd):
    BUILD.mkdir(parents=True, exist_ok=True); out, src = BUILD / name, HERE / src
    if not out.exists() or out.stat().st_mtime < src.stat().st_mtime: subprocess.run([*cmd, "-o", str(out), str(src)], check=True)
    return str(out)


def dump(where):
    """number of living blocks"""
    # with the turn: a thread that allocates meanwhile would crash the walk
    lib = ctypes.PyDLL(built("dump.so", "dump.c", "gcc", "-O2", "-shared", "-fPIC")); exe = os.path.realpath("/proc/self/exe")
    at = {w[2]: int(w[0], 16) for l in subprocess.run(["nm", exe], capture_output=True, text=True).stdout.splitlines() if len(w := l.split()) == 3 and w[2] in ("mi_heap_visit_blocks", "mi_heap_main")}
    if len(at) != 2: raise RuntimeError(f"{exe} is not LeanPython, or has lost its symbols")
    base = min(int(l.split("-")[0], 16) for l in open("/proc/self/maps") if l.rstrip().endswith(exe))
    lib.census.restype = ctypes.c_long; lib.census.argtypes = [ctypes.c_char_p, ctypes.c_void_p, ctypes.c_void_p]
    return lib.census(os.fsencode(where), base + at["mi_heap_visit_blocks"], base + at["mi_heap_main"])


def mappings(where):
    T, k = {}, None
    for l in open(where + "/smaps"):
        m = re.match(r"([0-9a-f]+)-([0-9a-f]+) \S+ \S+ \S+ \S+\s*(.*)", l)
        if m:
            f = m[3]; n = "heap of malloc (brk)" if f == "[heap]" else f if f.startswith("[") else "libraries" if ".so" in f else "files: the interpreter and others" if f.startswith("/") else "anonymous: mimalloc, malloc, stacks"
            k = T.setdefault(n, [0, 0])
        elif m := re.match(r"(Rss|Private_Dirty):\s+(\d+) kB", l): k[m[1] != "Rss"] += int(m[2]) * 1024
    print("\nPAGES of the process, resident, of which its own")
    for n, (r, d) in sorted(T.items(), key=lambda x: -x[1][0]):
        if r > 1e5: print(f"{r / 1e6:9.2f} MB {d / 1e6:8.2f}  {n}")


def malloc(where):
    lines = open(where + "/glibc.txt").read().splitlines(); print("\n" + lines[0][0].upper() + lines[0][1:])
    size = lambda l: int(re.search(r"(\d+) bytes", l)[1]); views = [l for l in lines[1:] if l.startswith("view")]; rest = [l for l in lines[1:] if l.startswith("size")]
    n, s = (sum(int(re.search(r, l)[1]) for l in views) for r in (r"(\d+) blocks", r"asleep\s+(\d+)"))
    print(f"{sum(map(size, views)) / 1e6:9.2f} MB, {n} views that C has of our objects, of which {s} asleep: kept for the next time (Capi/Core.lean, sweepSleepers)"); print(f"{sum(map(size, rest)) / 1e6:9.2f} MB, others")
    for l in sorted(views, key=size, reverse=True)[:12] + sorted(rest, key=size, reverse=True)[:6]: print("   ", l)


if __name__ == "__main__":
    if len(sys.argv) != 2: sys.exit(__doc__)
    subprocess.run([built("report", "report.cpp", "g++", "-O2", "-std=c++17"), sys.argv[1], str(HERE / "types.txt")], check=True); malloc(sys.argv[1]); mappings(sys.argv[1])
