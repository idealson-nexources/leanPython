# What lost its place among the things that a collection leaves aside comes back to it, though a collection had once seen something big that it could not leave
# aside. Counted in cells, not in time, as in gc_unchanged.py. CPython says nothing of the kind, and there is nothing to look at then.
import os, re, subprocess, sys

program = r'''
import gc, sys
def collect(what, k):
    sys.stderr.write("# " + what + "\n"); sys.stderr.flush()
    for i in range(k): gc.collect(0)
def build(n): return [{"id": i, "x": [i, (i, str(i))]} for i in range(n)]
class K: pass
class Q: pass
def function():
    temporary = build(20000)
    collect("", 3)
def generator():
    temporary = build(20000)
    yield
def suspended():
    g = generator(); next(g)
    collect("", 3)
registry = build(10000)
holder = [[[registry]]]
{how}()
collect("kept by a module", 2)
k = K(); k.__class__ = Q
collect("__class__ given", 1)
collect("after __class__", 3)
del registry  # the shortest path to it
collect("cut", 12)
collect("after the cut", 3)
'''
env = {**os.environ, "LEANPYTHON_GCSTATS": "1"}
env.pop("LEANPYTHON_GCCHECK", None)  # which adds searches of everything
for how in "function", "suspended":
    err = subprocess.run([sys.executable, "-c", program.replace("{how}", how)], env=env, stderr=subprocess.PIPE, text=True).stderr
    what, wrong, lines = "", [], 0
    for line in err.splitlines():
        if line.startswith("# "): what = line[2:]
        elif n := re.match(r"gc: (\d+) cells gone through, (\d+) anchored", line):
            lines += 1
            # 20,000 cells do not change
            if "after" in what and (int(n[1]) > 10000 or int(n[2]) < 20000): wrong.append((what, line))
        else: wrong.append((what, line))
    # a collection is one search at least
    if lines and lines < 24: wrong.append((lines, "searches"))
    print(how, "gone through again:", wrong)
