"""Where the instructions of one turn go: each function with all that it calls, its own part, and the largest of what it calls.

  tree.py BIN PROGRAM [TURNS] [LEAST]      BIN runs PROGRAM twice under callgrind, with 10 and with 10 + TURNS (1000) as `sys.argv[1]`: the difference
                                           leaves the start out. Functions below LEAST instructions (700) are left out.

PROGRAM does its work in a loop of `int(sys.argv[1])` turns, inside a function. One line: with what it calls, its own, name  <- callee instructions/calls.
`objects.py -f` gives the functions of one statement by their own part only; this shows on which path they are: a detour through several layers is seen at once.
"""
import collections, re, subprocess, sys, tempfile, threading

if len(sys.argv) < 3: sys.exit(__doc__)
exe, prog = sys.argv[1:3]
N = int(sys.argv[3]) if len(sys.argv) > 3 else 1000
LEAST = float(sys.argv[4]) if len(sys.argv) > 4 else 700


def run(n, d):
    r = subprocess.run(["valgrind", "--tool=callgrind", f"--callgrind-out-file={d}/{n}", exe, prog, str(n)], capture_output=True, text=True)
    if r.returncode: sys.exit(r.stderr)


def load(file):
    names, own, inc, calls = {}, collections.Counter(), collections.Counter(), collections.Counter()
    cur = callee = None; call = False
    for l in open(file):
        if m := re.match(r"(c?fn)=\((\d+)\)(?: (.*))?", l):
            if m[3]: names[m[2]] = m[3].strip()
            if m[1] == "fn": cur = names[m[2]]
            else: callee = names[m[2]]
        elif l.startswith("calls="):
            call = True; calls[cur, callee] += int(l[6:].split()[0])
        elif l[0] in "0123456789+-*":
            v = int(l.split()[-1])
            if call: inc[cur, callee] += v; call = False
            else: own[cur] += v
    return own, inc, calls


def short(s): return re.sub(r"lp_LeanPython_|LeanPython_VM_|_private_|_0_+|___x40_.*?hyg_\d+_*", "", s)[-62:]


with tempfile.TemporaryDirectory() as d:
    ts = [threading.Thread(target=run, args=(n, d)) for n in (10, 10 + N)]
    for t in ts: t.start()
    for t in ts: t.join()
    a, b = load(f"{d}/10"), load(f"{d}/{10 + N}")
own, inc, calls = [{k: (y[k] - x.get(k, 0)) / N for k in y} for x, y in zip(a, b)]
total, below = collections.Counter(own), collections.defaultdict(list)
for (f, g), v in inc.items():
    if f != g: total[f] += v
    below[f].append((v, calls[f, g], g))
for f, v in total.most_common():
    if v < LEAST: break
    print(f"{v:8.0f} {own.get(f, 0):6.0f} {short(f)}  <- " + "; ".join(f"{short(g)[-38:]} {x:.0f}/{n:.1f}" for x, n, g in sorted(below[f], reverse=True)[:5] if x > 150))
