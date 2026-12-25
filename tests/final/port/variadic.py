# What the functions of varargs.so give. PYTHONPATH: its folder.
import sys, varargs as v, warnings
warnings.simplefilter("always"); warnings.showwarning = lambda m, c, *a: print("warning", c.__name__, m)
def f(*a): return a
def show(n, *a, **k):
    for i in range(3):
        try: r = repr(getattr(v, n)(*a, **k)).replace(repr(v), "<module>").replace(repr(f), "<f>")
        except Exception as e: r = f"{type(e).__name__}: {e}"
        if i == 0: first = r; print(n, r)
        elif r != first: print("  then", r)
for n in "build doubles mixed vabuild few format vaformat bytesf vabytes error vaerror warn resource pack pack0 out print".split(): show(n, "é\n'")
for n in "call call1 method objargs objargs0 methargs many".split(): show(n, f)
show("call", len); show("objargs", len)
good = (1, 2.5, 3.5, "s", None, -4, -5 << 40, 1 << 63, 255, -300, "o", [1], "é", "true", 1 + 2j, -9, b"a\0b")
for n in "parse", "vaparse", "keys", "vakeys":
    show(n, *good); show(n); show(n, *good, 1)
    for i, bad in enumerate((None, "x", "x", 5, 5, 1.5, 1 << 70, "x", 256, 1 << 20, None, (1,), "ab", None, "x", 1 << 70, "text")):
        if i not in (10, 13): show(n, *good[:i], bad, *good[i + 1:])
for n in "keys", "vakeys": show(n, 1, y=b"zz", D=3j, o=5); show(n, 1, i=1); show(n, d=1.0); show(n, 1, q=1)
show("conv", 1, 2, 3, (4, 5), 6, 7, 8); show("conv", 1, 2, 3, (4,), 6, 7, 8); show("conv", 1, "x", 3, (4, 5), 6, 7, 8)
show("unpack", 1); show("unpack", 1, 2); show("unpack", *range(9)); show("unpack", *range(10))
a = object(); n = sys.getrefcount(a)
for g in "pack", "vaformat", "vaerror":
    for _ in range(100):
        try: getattr(v, g)(a)
        except KeyError: pass
print("references", sys.getrefcount(a) - n)
