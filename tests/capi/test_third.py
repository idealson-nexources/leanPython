import sys, third

def t(f, /, *a, **k):
    try:
        r = f(*a, **k)
        print(f.__name__, a, k, "->", type(r).__name__, r)
    except BaseException as e:
        print(f.__name__, a, k, "!", type(e).__name__, e, repr(e.__cause__), repr(e.__context__))

for a in (), (1,), (1, "x"), (1, "x", []), (1, 2), ("1",), (1, "a", 2, 3):
    t(third.stack, *a)
    t(third.unpack, *a)
    t(third.count, *a)
t(third.stack, x=1)
for a, k in [((), {}), ((1,), {}), ((1, 2), {}), ((1, 2, 3), {}), ((1,), {"two": 2, "three": 3}), ((1, 2), {"two": 2}), ((1,), {"four": 4}), ((1, 2, 3, 4), {}), ((), {"two": 2})]:
    t(third.old, *a, **k)
for a, k in [((), {}), ((1,), {}), ((1, 2), {}), ((1, 2, 3), {}), ((1, 2, 3), {"e": 5}), ((1, 2), {"c": 3, "e": 5}), ((1, 2, 3, 4), {"e": 5, "f": 6}),
             ((1, 2, 3, 4, 5), {"e": 5}), ((1, 2, 3), {"c": 3, "e": 5}), ((1, 2, 3), {"g": 3, "e": 5}), ((1, 2, 3, 4), {"f": 6}), ((1, 2, 3, 4, 5, 6, 7), {}),
             ((), {c: 1 for c in "abcdefg"}), ((1,), {"c": 3, "e": 5})]:
    t(third.clinic, *a, **k)
for a, k in [((), {}), ((1,), {}), ((1, 2), {}), ((), {"a": 1}), ((), {"b": 1}), ((1,), {"b": 2}), ((1,), {"a": 2}), ((1, 2, 3), {}), ((1,), {"c": 2}), ((), {"b": 2, "a": 1})]:
    t(third.dict, *a, **k)
    t(third.vararg, *a, **k)
t(third.none)
t(third.none, 1)
t(third.none, x=1)
t(third.cause, "x")
t(third.chain, KeyError(1))
t(third.key, (1, 2))
for f in len, "".join, t, dict.get, third.name, int, 5:
    print(third.name(f))
sys.unraisablehook = lambda u: print("unraisable", u.exc_type, u.exc_value, u.err_msg, u.object)
t(third.lost, 1)
t(third.ordered, "k")
t(third.files, [1, "a", (2.5, None)])
