# A collection goes only through what changed since the one before. This is counted in cells, not in time: a process of its own says what each search was
# about (`LEANPYTHON_GCSTATS`). CPython says nothing of the kind, and there is nothing to look at then.
import gc, os, re, subprocess, sys, weakref

program = r'''
import gc, sys, types
def collect(what):
    sys.stderr.write("# " + what + "\n"); sys.stderr.flush()
    gc.collect()
def build():
    out = []
    for block in range(4):
        out.append([{"id": i, "x": [i, (i, str(i))]} for i in range(5000)])
        if block == 3: collect("while it is built")
    return out
class K: pass
class Q: pass
keep = build()
collect("built"); collect("nothing changed")
keep[2][7]["id"] = 0; collect("one written"); collect("nothing changed since")
k = K(); collect("one object made")
k.__class__ = Q; collect("__class__ of an object"); collect("nothing changed after this")
m = types.ModuleType("m"); sys.modules["m"] = m
class M(types.ModuleType): pass
m.__class__ = M; collect("__class__ of a module"); collect("nothing changed at the end")
'''
env = {**os.environ, "LEANPYTHON_GCSTATS": "1"}
env.pop("LEANPYTHON_GCCHECK", None)  # which adds searches of everything
err = subprocess.run([sys.executable, "-c", program], env=env, stderr=subprocess.PIPE, text=True).stderr
what, wrong = "", []
for line in err.splitlines():
    if line.startswith("# "): what = line[2:]
    elif n := re.match(r"gc: (\d+) cells gone through, (\d+) anchored", line):
        # 40,000 cells do not change; what the interpreter has besides is a tenth of that
        if what not in ("", "while it is built", "built") and (int(n[1]) > 10000 or int(n[2]) < 40000): wrong.append((what, line))
    else: wrong.append((what, line))
print("gone through again:", wrong)

# the class that an object left is not kept by the path that went through it
def classes():
    class Old: pass
    class New: pass
    return Old(), New
o, New = classes()
gone = weakref.ref(type(o))
gc.collect(); gc.collect(); print("in use:", gone() is type(o))
o.__class__ = New
gc.collect(); print("left:", gone())
# nor one that something else still refers to lost
def two():
    class Old: pass
    class New: pass
    return Old(), Old(), New
o, other, New = two()
gone = weakref.ref(type(o))
gc.collect(); gc.collect(); o.__class__ = New; gc.collect()
print("kept by another object:", gone() is type(other), other.__class__.__name__)
