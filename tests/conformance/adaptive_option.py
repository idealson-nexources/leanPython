# code that is observed for its specialized instructions gives the same results: `-X adaptive` observes all of it
import subprocess
import sys

PROGRAM = '''
import gc, sys, traceback, weakref

class Told:
    def __init__(self, name): self.name = name
    def __del__(self): print("end of", self.name)

def order():
    a = Told("a")
    c = [Told("c"), a]
    a = None
    print("before")
    del c[0]
    c.clear()
    for d in map(Told, "def"): pass
    Told("temporary").name
    return d.name

result = order()
print(result)

def freed():
    class C:
        __slots__ = ("s", "__dict__", "__weakref__")
        x = 1
        def m(self): return self.x
        @property
        def p(self): return self.s
    class D(C):
        def m(self): return super().m()
    o = D(); o.s = 1; o.y = 2
    for _ in range(60): o.m(); o.p; o.y; C.x; o.y = 3; o.s = 4; D()
    def f(): return o
    return [weakref.ref(x) for x in (C, D, o, f)]

refs = freed()
gc.collect()
print([ref() for ref in refs])

def changing(n):
    class A: v = 1
    class B:
        def __init__(self): self.v = 2
        def __getattr__(self, name): return name
    out = []
    a, b = A(), B()
    for i in range(n):
        x = b if i % 7 == 3 else a
        out.append((x.v, type(x).__name__, i + (1.5 if i % 11 == 5 else 1), [1, 2, 3][i % 3], {i: i}[i]))
        if i == n // 2:
            A.v = property(lambda self: "property")
            del b.v
        if i == n - 5: A.v = 9
    return out

print(changing(100))

def deep(n): return 0 if n == 0 else 1 + deep(n - 1)
print(deep(900))
sys.setrecursionlimit(200)
try: deep(1000)
except RecursionError as error: print(error, len(traceback.extract_tb(error.__traceback__)))

def fails(x):
    try:
        return [y.missing for y in (x,
                                    2)]
    finally:
        print("finally")

for _ in range(30):
    try: "a".upper()
    finally: pass
try: fails(1)
except AttributeError: traceback.print_exc(file=sys.stdout)
'''

runs = [subprocess.run([sys.executable, *options, "-c", PROGRAM], capture_output=True, text=True)
        for options in ((), ("-X", "adaptive"))]
print(runs[0].stdout)
print(runs[0].stderr, [run.returncode for run in runs])
print(runs[0].stdout == runs[1].stdout, runs[0].stderr == runs[1].stderr)
