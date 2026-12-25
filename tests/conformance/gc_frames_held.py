# What only the variables of running functions lead to is left aside too by a collection, as long as it does not change. Counted, as in gc_unchanged.py: CPython
# says nothing, and there is nothing to look at then.
import gc, os, re, subprocess, sys

program = r'''
import gc, sys, threading
def collect(what):
    sys.stderr.write("# " + what + "\n"); sys.stderr.flush()
    gc.collect()
def build(): return [{"id": i, "x": [i, (i, str(i))]} for i in range(20000)]
def twice(what):
    gc.collect(); gc.collect()
    collect(what)

def one():
    keep = build()
    twice("a variable")
    keep[7]["id"] = 0; collect("one of them written")
    other = [keep]; keep = None; twice("in another variable")
    return len(other)
one()

def two():
    keep = build()
    def inner(): twice("a variable of the caller, in a closure"); return keep
    inner()
two()

def three(keep):
    # what this one refers to is a part of what its caller has: this goes, and the rest stays
    part = keep[5000:]
    twice("a part, in a function called")
def calls():
    keep = build(); three(keep); collect("after the call"); collect("and later")
calls()

exec("keep = build(); twice('names given to exec')", {"build": build, "twice": twice})
class C:
    keep = build(); twice("the body of a class"); del keep
def gen():
    keep = build()
    twice("a generator that runs")
    yield len(keep)
next(gen())

ready, end = threading.Event(), threading.Event()
def thread():
    keep = build()
    ready.set(); end.wait()
    return len(keep)
t = threading.Thread(target=thread); t.start(); ready.wait()
twice("another thread"); end.set(); t.join()

# reached from a module first: a variable that refers to it as well does not take it along when it ends
registry = build()
def request():
    env = registry
    gc.collect(); gc.collect()
request(); collect("after the request")
'''
env = {**os.environ, "LEANPYTHON_GCSTATS": "1"}
env.pop("LEANPYTHON_GCCHECK", None)  # which adds searches of everything
err = subprocess.run([sys.executable, "-c", program], env=env, stderr=subprocess.PIPE, text=True).stderr
what, wrong, seen = "", [], []
for line in err.splitlines():
    if line.startswith("# "): seen.append(what := line[2:])
    elif n := re.match(r"gc: (\d+) cells gone through, (\d+) anchored", line):
        # 40,000 cells do not change; what the interpreter has besides is a tenth of that
        if what and (int(n[1]) > 10000 or int(n[2]) < 40000): wrong.append((what, line))
        what = ""  # what comes between two of these is not looked at
    else: wrong.append((what, line))
print(len(seen), "collections, gone through again:", wrong)
