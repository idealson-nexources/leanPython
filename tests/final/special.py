"""The classes of the library and which special methods each has of its own. Run it with both interpreters; the lines are sorted, for `diff`."""
import sys, warnings, importlib, gc, io, contextlib; warnings.simplefilter("ignore")
bad = ("antigravity", "this", "idlelib", "turtle", "tkinter", "lib2to3", "test", "__main__", "ensurepip", "venv")
for m in sorted(sys.stdlib_module_names):
    if m.split(".")[0] in bad or m.startswith("_test") or m.startswith("_xx"): continue
    try: 
        with contextlib.redirect_stdout(io.StringIO()): importlib.import_module(m)
    except BaseException: pass
out = set(); seen = {}; todo = [object]
while todo:
    c = todo.pop()
    if id(c) in seen: continue
    seen[id(c)] = c
    try: todo += type.__subclasses__(c)
    except TypeError: pass
for c in sorted(seen.values(), key=lambda c: (c.__module__ if isinstance(c.__module__, str) else "", c.__qualname__)):
    v = vars(c)
    out.add(" ".join((str(c.__module__), c.__qualname__, *(n for n in ("__new__", "__init__", "__call__", "__del__", "__reduce__", "__getstate__", "__hash__", "__eq__", "__iter__", "__next__") if n in v))))
print("\n".join(sorted(out)))
