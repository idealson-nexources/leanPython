# The chain of `__context__`: where a new cycle is cut, old cycles, and chains longer than 10000.
def names(e):
    out, seen = [], set()
    while e is not None:
        out.append(str(e))
        if id(e) in seen: out.append("CYCLE"); break
        seen.add(id(e)); e = e.__context__
    return out
def make(*ns): return [ValueError(n) for n in ns]
def nested(raisers):
    "each raiser runs while the one before is handled"
    def go(i):
        if i == len(raisers): return
        try: raise raisers[i]
        except ValueError as x:
            go(i + 1)
    try: go(0)
    except ValueError as e: return e
a, b, c, d = make("a", "b", "c", "d")
nested([a, b, c, a]); print("a b c a", [names(x) for x in (a, b, c)])
a, b, c, d = make("a", "b", "c", "d")
nested([a, b, c, b]); print("a b c b", [names(x) for x in (a, b, c)])
a, b, c, d = make("a", "b", "c", "d")
nested([a, b, c, d, b, d, a]); print("abcdbda", [names(x) for x in (a, b, c, d)])
a, b, c, d = make("a", "b", "c", "d")
nested([a, a]); print("a a", names(a))
# an exception that already has a context
a, b, c, d = make("a", "b", "c", "d")
a.__context__ = d; nested([b, a]); print("ctx replaced", names(a), names(d))
# already raised (has a traceback), then raised again beside another
a, b, c, d = make("a", "b", "c", "d")
nested([a]); nested([b, a]); print("raised before", names(a), names(b))
nested([c, a]); print("raised twice", names(a), names(b), names(c))
# a cycle that was there
a, b, c, d = make("a", "b", "c", "d")
a.__context__ = b; b.__context__ = c; c.__context__ = b
nested([a, d]); print("old cycle", [names(x) for x in (a, b, c, d)])
a, b, c, d = make("a", "b", "c", "d")
a.__context__ = b; b.__context__ = a
nested([d, a]); print("old cycle raised", [names(x) for x in (a, b, d)])
# passing through functions, finally, with, generators, throw
a, b, c, d = make("a", "b", "c", "d")
def deep(x, n):
    if n: deep(x, n - 1)
    else: raise x
try:
    try: deep(a, 3)
    except ValueError:
        try: deep(b, 3)
        finally:
            try: deep(a, 2)
            except ValueError: pass
except ValueError as e: print("finally", names(e), names(a))
def gen():
    try: yield
    except ValueError: raise a
a, b, c, d = make("a", "b", "c", "d")
g = gen(); next(g)
try:
    try: raise b
    except ValueError: g.throw(c)
except ValueError as e: print("throw", names(e), names(b), names(c))
g = gen(); next(g)
try:
    try: raise a
    except ValueError: g.throw(c)
except ValueError as e: print("throw a", names(e), names(c))
a, b, c, d = make("a", "b", "c", "d")
class CM:
    def __enter__(s): pass
    def __exit__(s, *x): raise a
try:
    try: raise a
    except ValueError:
        with CM(): raise b
except ValueError as e: print("with", names(e), names(b))
a, b, c, d = make("a", "b", "c", "d")
try:
    try: raise a
    except ValueError as x:
        try: raise b from a
        except ValueError: raise a from b
except ValueError as e: print("from", names(e), names(b), e.__cause__, b.__cause__)
a, b, c, d = make("a", "b", "c", "d")
def bad(): raise a
try:
    try: raise a
    except ValueError:
        try: raise b
        except ValueError: sorted([1, 2], key=lambda x: bad())
except ValueError as e: print("through C", names(e), names(b))
a, b, c, d = make("a", "b", "c", "d")
try:
    try: raise a
    except ValueError:
        try: raise b
        except ValueError: next(x for x in [1] if bad())
except ValueError as e: print("generator", names(e), names(b))
# to its end, however long the chain is
def link(n):
    "the first and the last of n exceptions, each the context of the next"
    first = last = ValueError(0)
    for i in range(1, n):
        x = ValueError(i); x.__context__ = last; last = x
    return first, last
def length(e):
    n, seen = 0, set()
    while e is not None:
        if id(e) in seen: return n, "CYCLE"
        seen.add(id(e)); n += 1; e = e.__context__
    return n
for n in 9000, 9999, 10001, 10002, 30000:
    a, z = link(n)
    try:
        try: raise z
        except ValueError: raise a
    except ValueError as e: print(n, e is a, length(a), length(z))
# never raised, but set as a context by hand
a, b, c, d = make("a", "b", "c", "d")
b.__context__ = a; c.__context__ = b
try:
    try: raise c
    except ValueError: raise a
except ValueError as e: print("by hand", names(a), names(b), names(c))
def one():
    "the only name of the exception raised is the one in the chain"
    x = ValueError("x"); y = ValueError("y"); y.__context__ = x; x = None
    try:
        try: raise y
        except ValueError: raise y.__context__
    except ValueError as e: print("only in the chain", names(e), names(y))
one()
