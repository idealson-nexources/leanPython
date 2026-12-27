"""Run `ops.py` with CPython and with LeanPython, and show the calls whose results differ.

    python3 tests/random_texts/compare.py CPYTHON LEANPYTHON [FIRST_SEED [LAST_SEED [COUNT]]]
"""
import os
import subprocess
import sys

ops = os.path.join(os.path.dirname(os.path.abspath(__file__)), "ops.py")
reference, ours = map(os.path.abspath, sys.argv[1:3])
first, last, count = [int(x) for x in sys.argv[3:]] + [1, 3, 4000][len(sys.argv) - 3:]
bad = 0
for seed in range(first, last + 1):
    a, b = (subprocess.run([exe, "-X", "utf8", ops, str(seed), str(count)], capture_output=True, text=True, errors="backslashreplace") for exe in (reference, ours))
    x, y = a.stdout.splitlines(), b.stdout.splitlines()
    if len(x) != count or len(y) != count:
        print(f"seed {seed}: {len(x)} and {len(y)} lines of {count}", a.stderr[-300:], b.stderr[-300:])
        bad += 1
    diff = [(p, q) for p, q in zip(x, y) if p != q]
    for p, q in diff:
        print(f"seed {seed}\n  {p}\n  {q}")
    print(f"seed {seed}: {len(diff)} of {count} differ", flush=True)
    bad += len(diff)
sys.exit(bad > 0)
