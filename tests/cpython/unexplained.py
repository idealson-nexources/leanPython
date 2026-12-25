"""The failures of a run of `test_cpython.sh` that no line of `known.txt` explains, and the files that a signal stopped: unexplained.py FOLDER (its `OUT`)."""
import glob
import os
import re
import sys
pats = [l.split(" | ")[0].strip() for l in open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "known.txt")) if " | " in l and not l.startswith("#")]
pats = [re.compile(p) for p in pats]
n = bad = 0
for f in sorted(glob.glob(sys.argv[1] + "/test_*.txt")):
    name = os.path.basename(f)[:-4]
    for m in re.finditer(r"^(?:FAIL|ERROR): (\S+)(?: \(([^)\n]*)\))?.*", open(f, errors="replace").read(), re.M):
        n += 1
        full = (m[2] or m[1]).removeprefix("test.")
        tries = [full, m[1], name + "." + m[1], name + " " + m[0]]
        if not any(p.search(t) for p in pats for t in tries):
            bad += 1; print(name, m[0][:170])
stopped = re.findall(r"^NONE (\S+) \[(1[2-9]\d)\]", open(sys.argv[1] + "/summary.txt").read(), re.M)
for name, code in stopped:
    print(name, "stopped, exit status", code)
bad += len(stopped)
print(n, "failures,", bad, "without a reason")
sys.exit(bad > 0)
