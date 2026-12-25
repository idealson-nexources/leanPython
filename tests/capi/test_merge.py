import collections, re, signal, warnings
from merge import merge, resize, text, odict, interrupted

def attempt(name, f, *a):
    with warnings.catch_warnings(record=True) as w:
        warnings.simplefilter("always")
        try: r = f(*a)
        except Exception as e: r = type(e).__name__, re.sub(r"Objects/\w+\.c:\d+: ", "", str(e))  # CPython says where it was refused
    print(name, r if not isinstance(r, bytes) else (len(r), r[:8]), [str(x.message) for x in w])

class K:
    def __init__(self, n, f=None): self.n, self.f = n, f
    def __hash__(self): return self.n % 4
    def __eq__(self, o):
        for x in self, o:
            if x.f: f, x.f = x.f, None; f()
        return self.n == o.n
    def __repr__(self): return f"K{self.n}"

for how in 0, 1, 2:
    for what in "del next", "del last", "add", "set next", "clear", "clear self", "nothing":
        a = {K(1): 1, K(3): 3}; b = {}
        ks = [K(i) for i in ((5, 6, 7, 8, 9, 1) if how < 2 else (5, 6, 7, 8, 9, 10))]
        for k in ks: b[k] = k.n * 10
        def act():
            if what == "del next": del b[ks[1]]
            if what == "del last": del b[ks[5]]
            if what == "add": b["new"] = 1
            if what == "set next": b[ks[1]] = "changed"
            if what == "clear": b.clear()
            if what == "clear self": a.clear()
        ks[0].f = act
        attempt(f"{how} {what}", merge, a, b, how); print("  ", a)
    a = {1: 2}; attempt("itself", merge, a, a, how); print("  ", a)
    attempt("the same key", merge, {1: 2, 3: 4}, {0: 1, 3: 5}, how)
    attempt("no mapping", merge, {}, 5, how)

for n in 0, 3, 6, 9, -1, 2 ** 62, 2 ** 63 - 1: attempt(f"resize {n}", resize, n)

for i in range(4):
    for s, enc in ("abc", "rot13"), ("abc", "utf-8"), ("abc", None), ("616263", "hex"), (b"abc", "rot13"), ("abc", "none"): attempt(f"text {i} {enc}", text, i, s, enc)

class O(collections.OrderedDict):
    def __setitem__(self, k, v): print("set", k); super().__setitem__(k, v)
    def __delitem__(self, k): print("del", k); super().__delitem__(k)
o = O()
for a in (3, 4), (1, 2), (3, 5), (1,), (1,), ([], 1), ([],): attempt(f"odict {a}", odict, o, *a)
print(o)

for h in signal.default_int_handler, lambda *a: print("handler"), signal.SIG_IGN:
    signal.signal(signal.SIGINT, h); attempt("interrupted", interrupted)
