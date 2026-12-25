import sys, os, gc
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from use import use
gc.disable()
class A:
    def __init__(s, x): s.x = x; s.y = 1
    def m(s): return s.x
class S:
    __slots__ = ("x",)
def f(a): return a
def g():
    while True: yield 1
C = {"empty for": "pass", "i+1": "i + 1", "local=local": "b = i", "a<b": "i < 5", "if": "\n  if i: pass", "float mul": "1.5 * fl", "list[i]": "L[2]", "list[i]=": "L[2] = i",
 "dict[k]": "D['a']", "o.x": "o.x", "o.x=": "o.x = i", "slot": "sl.x", "f(i)": "f(i)", "o.m()": "o.m()", "A(i)": "A(i)", "len(L)": "len(L)", "L.append": "L2.append(i)", "tuple": "(i, i)", "unpack": "a, b = T", "next(gen)": "next(G)", "str+": "s1 + s2", "global": "GL", "try": "\n  try: pass\n  except E: pass"}
want = sys.argv[1:]
for n, st in C.items():
    if want and n not in want: continue
    d = {"A": A, "f": f, "GL": 1}
    exec("def t(n, o, sl, L, L2, D, T, G, s1, s2, fl, f, A, E=KeyError):\n for i in range(n):\n  " + st, d); t = d["t"]
    sl = S(); sl.x = 1; r = []
    for _ in range(5):
        a = (A(1), sl, [1, 2, 3], [], {"a": 1}, (1, 2), g(), "abc", "def", 2.5, f, A)
        x = use(); t(100000, *a); y = use(); r.append(((y[1] - x[1]) / 1e5, (y[0] - x[0]) / 1e5))
    print(n, *min(r), sep="\t")
