"""Iterators of an OrderedDict that changes: when they notice, and when they are at their end already"""
from collections import OrderedDict as O
import operator
for make in O, dict:
    for mk in iter, reversed, lambda d: iter(d.items()), lambda d: reversed(d.values()):
        for act in lambda d: d.__setitem__("z", 1), lambda d: d.__delitem__("a"), lambda d: d.clear(), lambda d: (d.pop("a"), d.__setitem__("a", 1)):
            d = make(a=1, b=2, c=3); n = 0
            try:
                for x in mk(d):
                    n += 1
                    if n == 3: act(d)
                print(make.__name__, "ended", n)
            except RuntimeError as e: print(make.__name__, e, n)
        i = mk(d); list(i); print(i.__reduce__(), operator.length_hint(i, 7))
import copy
od = O(a=1, b=2, c=3)
def attempt(name, f, *a):
    try: r = f(*a)
    except Exception as e: r = type(e).__name__, str(e)[:60]
    print(name, r)
for mk in reversed, lambda o: reversed(o.keys()), lambda o: reversed(o.values()), lambda o: reversed(o.items()), iter, lambda o: iter(o.items()):
    i = mk(od); print(type(i), type(i).__name__, next(i)); attempt("red", lambda: i.__reduce__()); attempt("copy", lambda: list(copy.copy(i))); print(list(i), list(i))
    attempt("hint", lambda: operator.length_hint(mk(od)))
    for act in lambda o: o.__setitem__("z", 1), lambda o: o.__delitem__("a"), lambda o: o.move_to_end("a"), lambda o: o.clear(), lambda o: o.__setitem__("a", 9), lambda o: (o.pop("c"), o.__setitem__("c", 1)):
        o = O(a=1, b=2, c=3); i = mk(o); print(next(i)); act(o); attempt("changed", lambda: list(i)); attempt("again", lambda: list(i))
    o = O(); i = mk(o); attempt("empty", lambda: list(i)); o["a"] = 1; attempt("empty 2", lambda: list(i))
    o = O(); i = mk(o); o["a"] = 1; attempt("empty 3", lambda: list(i))
class S(O): pass
print(list(reversed(S(a=1, b=2))), [*reversed(S(a=1).items())])
