import override
# methods of a class written in Python on top of a built-in type are what C's functions call
ns = dict(__len__=lambda s: 42, __getitem__=lambda s, i: ("item", i) if not isinstance(i, int) or i < 3 else [][0], __iter__=lambda s: iter("it"), __contains__=lambda s, x: True, __str__=lambda s: "str", __repr__=lambda s: "repr",
  __hash__=lambda s: 7, __add__=lambda s, o: "add", __index__=lambda s: 5, __float__=lambda s: 1.5, __int__=lambda s: 6, __eq__=lambda s, o: "eq", __lt__=lambda s, o: "lt", __bool__=lambda s: False,
  __bytes__=lambda s: b"bytes", __neg__=lambda s: "neg", __mul__=lambda s, o: "mul", __format__=lambda s, f: "fmt")
def show(x):
    try: return repr(x)
    except Exception as e: return "unprintable"
for b, v in (object, ()), (list, ([1, 2],)), (tuple, ((1, 2),)), (dict, ({"a": 1, 0: 2},)), (str, ("ab",)), (bytes, (b"ab",)), (bytearray, (b"ab",)), (int, (3,)), (float, (3.5,)), (set, ({1},)), (frozenset, ({1},)):
    one = {k: ns[k] for k in ("__hash__", "__str__", "__repr__")}
    print(b.__name__, [show(x) for x in override.all(type("X", (b,), one)(*v))])
    print("  all", [show(x) for x in override.all(type("Y", (b,), ns)(*v))])
    ns["__setitem__"] = ns["__delitem__"] = ns["__missing__"] = ns["keys"] = ns["append"] = ns["get"] = lambda *a: "not asked"
    print("  direct", [repr(x) if type(x).__repr__ is not one["__repr__"] else "x" for x in override.direct(type("Y", (b,), ns)(*v))])
    for k, f in ns.items(): print("  ", k, [show(x) for x in override.all(type("Z", (b,), one | {k: f})(*v))])
print(override.cut(), override.cut() + [3])
