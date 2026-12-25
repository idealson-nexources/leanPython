import warnings
with warnings.catch_warnings(record=True) as w:
    warnings.simplefilter("always")
    import names
for x in w: print(x.category.__name__, x.message)


def show(f):
    try: r = f()
    except Exception as e: return type(e).__name__ + ": " + str(e)
    return r if isinstance(r, str) else type(r).__name__


for n in "Plain", "Get", "Dict", "Short", "Heap", "HeapGet", "HeapFixed", "HeapShort", "HeapShortGet":
    c = getattr(names, n)
    print(n, "|", show(lambda: c.__module__), "|", show(lambda: c().__module__), "|", show(lambda: c.__dict__["__module__"]), "|", show(lambda: repr(c)), "|", show(lambda: c.__name__))
    def put(): c.__module__ = "given"
    print("  set", show(put), "|", show(lambda: c.__module__), "|", show(lambda: c().__module__))
    class D(c): pass
    print("  derived", D.__module__, "|", show(lambda: D().__module__))
