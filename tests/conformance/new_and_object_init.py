# Classes that have `object.__init__` and a `__new__` of their own or of a built-in type: who refuses arguments; `__new__` wrapped in several ways
def show(name, f):
    try: r = f()
    except Exception as e: r = f"{type(e).__name__}: {e}"
    print(name, r)
class Plain: pass
class New:
    def __new__(cls, *a, **k): print("new", cls.__name__, a, k); return super().__new__(cls)
class Sub(New): pass
class Init(New):
    def __init__(self, *a, **k): print("init", a, k)
class ObjInit(New): __init__ = object.__init__
class Other(New):
    def __new__(cls, *a): return Plain() if a else 5
class Child(New):
    def __new__(cls, *a): return super().__new__(Grand, *a) if cls is Child else super().__new__(cls, *a)
class Grand(Child):
    def __init__(self, *a): print("grand", a)
class Static:
    @staticmethod
    def __new__(cls, *a): return object.__new__(cls)
class MyStatic(staticmethod):
    def __get__(self, o, c=None): print("get", o, c.__name__); return super().__get__(o, c)
class Wrapped:
    __new__ = MyStatic(lambda c, *a: object.__new__(c))
class Text(str): pass
class Number(int): pass
class Pair(tuple): pass
class TextInit(str):
    def __init__(self, *a, **k): print("text", a, k)
class TextNew(str):
    def __new__(cls, a, b): return super().__new__(cls, a + b)
class Bad:
    __new__ = staticmethod(5)
for c in Plain, New, Sub, Init, ObjInit, Other, Child, Grand, Static, Wrapped, Text, Number, Pair, TextInit, TextNew, Bad:
    for a, k in ((), {}), (("1",), {}), (("1", "2"), {}), ((), {"x": 1}):
        show(f"{c.__name__} {a} {k}", lambda: type(c(*a, **k)).__name__)
New.__init__ = lambda self, *a, **k: print("late init", a)
show("late", lambda: type(Sub(1)).__name__)
del New.__init__
show("gone", lambda: type(Sub(1)).__name__)
show("direct", lambda: Text("a").__init__(1, 2))
show("direct plain", lambda: Plain().__init__(1))
