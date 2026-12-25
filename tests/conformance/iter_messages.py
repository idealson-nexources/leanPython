# Where CPython puts its own message in place of a TypeError raised by `iter()`.
import collections, os, socket, time, types
class I:
    def __iter__(self): raise TypeError("own message")
class V:
    def __iter__(self): raise ValueError("own value")
class N:
    def __iter__(self): return 5
class Sub(TypeError): pass
class S:
    def __iter__(self): raise Sub("subclass")
class P: __iter__ = None
class G:
    def __getitem__(self, k): raise TypeError("getitem")
class K:
    def __init__(self, keys): self.k = keys
    def keys(self): return self.k
    def __getitem__(self, k): raise KeyError(k) if k else IndexError(k)
def show(name, f, o):
    try: r = f(o)
    except Exception as e: r = f"{type(e).__name__}: {e}"
    print(f"{name:12} {type(o).__name__}{'.' + type(o.k).__name__ if type(o) is K else '':5} {r}")
def ex(text):
    ns = {}; exec("def f(x):\n l = [1, 2, 3]; b = bytearray(b'abc'); d = {}\n " + text.replace("\n", "\n "), ns); return ns["f"]
def names(o):
    m = types.ModuleType("m"); m.__all__ = o; import sys; sys.modules["m_all"] = m; exec("from m_all import *", {})
TESTS = {"in": ex("return 1 in x"), "not in": ex("return 1 not in x"), "str.join": "".join, "bytes.join": b"".join, "slice": ex("l[0:1] = x"), "slice 2": ex("l[::2] = x"), "extend": ex("l.extend(x)"),
    "+=": ex("l += x"), "bytes": bytes, "bytearray": bytearray, "b slice": ex("b[0:1] = x"), "b extend": ex("b.extend(x)"), "unpack": ex("a, c = x"), "*args": ex("ex(*x)"), "[*x]": ex("return [*x]"),
    "**x": ex("ex(**x)"), "{**x}": ex("return {**x}"), "dict": dict, "update": ex("d.update(x)"), "|=": ex("d |= x"), "dict([x])": lambda x: dict([x]), "namespace": ex("import types; types.SimpleNamespace(**x)"),
    "import *": names, "struct_time": time.struct_time, "list": list, "tuple": tuple, "set": set, "deque": collections.deque, "for": ex("for _ in x: pass"), "sendmsg": lambda x: socket.socket().sendmsg(x),
    "writev": lambda x: os.writev(1, x), "slots": lambda x: type("A", (), {"__slots__": x}).__name__, "hex": b"ab".hex}
for name, f in TESTS.items():
    for o in I(), V(), N(), S(), P(), G(), K(I()), K(5), K(V()), K(N()), 5: show(name, f, o)
class X:
    def __index__(self): print("index"); return 1
class Grow:
    def __init__(self, l): self.l = l
    def __iter__(self): print("iter"); self.l.append(9); self.l.append(8); return iter([1, 2])
def put(l, s, v): l[s] = v(l) if callable(v) else v; return l
for step in None, 2, 0: show("order", lambda o: put([1, 2, 3], slice(X(), 100, step), Grow), 0)
for l in [1, 2, 3], bytearray(b"abc"):
    for s in slice("a", 2), slice(0, 2, "a"), slice(0, 2, 0):
        for v in 5, V(), [1], None: show("order", lambda o: put(l, s, v), 0)
