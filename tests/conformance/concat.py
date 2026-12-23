import operator, array, collections
class L(list): pass
class A:
    def __add__(s, o): return "add"
    def __radd__(s, o): return "radd"
class AS(A):
    def __getitem__(s, i): raise IndexError
class LR(list):
    def __radd__(s, o): return "LR.radd"
class LA(list):
    def __add__(s, o): return "LA.add"
    def __iadd__(s, o): return "LA.iadd"
vs = [[1], (1,), "a", b"a", bytearray(b"a"), L([2]), LR([3]), LA([4]), A(), AS(), 1, None, {1: 2}, {1}, range(2), memoryview(b"ab"), collections.deque([1]), array.array("b", b"z"), collections.Counter("a"), collections.UserList([1])]
import copy
for f in operator.concat, operator.iconcat:
    for a in vs:
        for b in vs:
            if type(a) is memoryview: x = a
            else: x = copy.copy(a)
            try: r = f(x, b)
            except Exception as e: r = f"{type(e).__name__}: {e}"
            print(f.__name__, type(a).__name__, type(b).__name__, r)
# in-place methods called by name
for a in [1], bytearray(b"ab"), collections.deque([1]), array.array("b", b"z"):
    for n in "__iadd__", "__imul__":
        for b in 3, 0, "x", b"cd", range(2), memoryview(b"ef"), None, 1.5:
            x = copy.copy(a)
            try: r = getattr(x, n)(b); print(type(a).__name__, n, r is x, x)
            except Exception as e: print(type(a).__name__, n, type(e).__name__, e)
b = bytearray(b"ab"); v = memoryview(b)
for f in lambda: b.__iadd__(b"c"), lambda: b.__imul__(2), lambda: b.__imul__(1), lambda: b.__iadd__(b""):
    try: print(f())
    except BufferError as e: print(e)
