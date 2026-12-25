"""Two interpreters compared in instructions, which hardly depend on the load of the machine.

  compare.py A B [program…]               the programs of programs.py (all 64: about a quarter of an hour for each interpreter), and their mean; then those of apart.py
  compare.py A B -c SETUP STATEMENT [N]   one statement: instructions of a turn, from the difference between 2 N and 7 N turns (N: 1000)

Both are counted at once; one after the other with JOBS=1.
"""
import concurrent.futures as cf, os, sys
from count import APART, PROGRAMS, binary, collected, geo, programs

if len(sys.argv) < 3: sys.exit(__doc__)
a, b = map(binary, sys.argv[1:3]); rest = sys.argv[3:]
with cf.ThreadPoolExecutor(int(os.environ.get("JOBS", "2"))) as ex:
    if rest[:1] == ["-c"]:
        if not 3 <= len(rest) <= 4: sys.exit(__doc__)
        n = int(rest[3]) if len(rest) == 4 else 1000
        def turn(x):
            code = lambda k: [x, "-c", f"{rest[1]}\nfor _ in range({k * n}):\n {rest[2]}"]
            # the first run of an interpreter may compile the library, and keep it
            collected(code(0)); return (collected(code(7)) - collected(code(2))) / (5 * n)
        x, y = ex.map(turn, (a, b)); print(f"{x:.0f} {y:.0f} instructions a turn, {y / x:.3f} times")
    else:
        def show(file):
            x, y = ex.map(lambda i: programs(i, *rest, file=file), (a, b))
            if x.keys() != y.keys(): sys.exit(f"not the same programs: {sorted(x.keys() ^ y.keys())}")
            r = {k: y[k] / x[k] for k in x}
            if r: print("program                    A (M)      B (M)      B / A")
            for k in sorted(r, key=r.get): print(f"{k:20} {x[k] / 1e6:11.2f} {y[k] / 1e6:10.2f} {r[k]:10.3f}")
            return r
        r = show(PROGRAMS)
        if r: print(f"geometric mean of {len(r)}: {geo(r.values()):.4f}", flush=True)
        if not show(APART) and not r: sys.exit("no such program")
