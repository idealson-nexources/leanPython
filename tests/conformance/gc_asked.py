# A program that calls gc.collect() for each piece of its work, with a big heap that nothing in a module leads to: each call is one collection, and does not bring
# a second one shortly after. Counted, as in gc_unchanged.py: CPython says nothing, and there is nothing to look at then.
import gc, os, subprocess, sys, weakref

program = r'''
import gc, sys
def say(what): sys.stderr.write("# " + what + "\n"); sys.stderr.flush()
def holds():
    big = [[i] for i in range(100000)]
    yield
    yield len(big)
g = holds(); next(g)
gc.collect(); gc.collect()
for turn in range(4):
    say("asked"); gc.collect()
    say("work")
    for i in range(15000): [None]
for turn in range(4):
    say("asked"); gc.collect(); gc.disable(); gc.enable()
    say("work after gc.enable")
    for i in range(15000): [None]
say("end")
'''
env = {**os.environ, "LEANPYTHON_GCSTATS": "1"}
env.pop("LEANPYTHON_GCCHECK", None)  # which adds searches of everything
err = subprocess.run([sys.executable, "-c", program], env=env, stderr=subprocess.PIPE, text=True).stderr
what, came, other = "", {}, []
for line in err.splitlines():
    if line.startswith("# "): what = line[2:]
    elif line.startswith("gc: "): came[what] = came.get(what, 0) + 1
    else: other.append(line)
print("not asked for:", {k: n for k, n in came.items() if k.startswith("work")}, other)

# but one comes all the same: a program may wait for it
class K: pass
def cycle():
    a, b = K(), K()
    a.b, b.a = b, a
    ended = []
    refs.append(weakref.ref(a, ended.append))
    return ended
refs = []
gc.collect()
ended, made = cycle(), []
while not ended and len(made) < 1000000: made.append([None])
print("the next one came:", len(ended))
gc.disable()
gc.collect(); gc.enable()
ended, made = cycle(), []
while not ended and len(made) < 1000000: made.append([None])
print("and after gc.enable:", len(ended))
