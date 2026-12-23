# `+` and `*` of a class derived from a sequence: the methods of numbers come first, those of sequences after them
import collections, array
class A:
    def __radd__(s, o): return "radd"
    def __rmul__(s, o): return "rmul"
class No:
    def __radd__(s, o): return NotImplemented
    def __rmul__(s, o): return NotImplemented
class Ix:
    def __index__(s): return 2
class Buf:
    def __buffer__(s, f): return memoryview(b"buf")
class S(str): pass
class L(list): pass
class T(tuple): pass
class B(bytes): pass
class BA(bytearray): pass
class D(collections.deque): pass
class AR(array.array): pass
class LA(list):
    def __add__(s, o): return "LA.add"
class LM(list):
    def __rmul__(s, o): return "LM.rmul"
    def __radd__(s, o): return "LM.radd"
left = [S("x"), L([1]), T((1,)), B(b"x"), BA(b"x"), D([1]), AR("b", b"x"), LA([1]), LM([1]), "x", [1], (1,), b"x", bytearray(b"x"), collections.deque([1]), 2, True, 1.5]
right = [A(), No(), Ix(), Buf(), S("y"), L([2]), T((2,)), B(b"y"), BA(b"y"), D([2]), LA([2]), LM([2]), "y", [2], (2,), b"y", 2, True, 1.5, None, memoryview(b"z")]
for x in left:
    for y in right:
        for n, f in ("+", lambda: x + y), ("*", lambda: x * y), ("r+", lambda: y + x), ("r*", lambda: y * x):
            try: r = f(); r = f"{type(r).__name__} {r!r}"
            except Exception as e: r = f"{type(e).__name__}: {e}"
            print(type(x).__name__, n, type(y).__name__, r)
