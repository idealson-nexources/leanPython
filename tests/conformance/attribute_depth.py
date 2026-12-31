# Attributes that ask for attributes, as deep as Python lets them: the same depth and the same error as CPython, and the process goes on.
import sys, types, functools

seen = 0


def reached(run, limit):
    global seen
    seen = 0
    old = sys.getrecursionlimit()
    sys.setrecursionlimit(limit)
    try:
        run()
        end = "ends"
    except RecursionError as e:
        end = f"{type(e).__name__}: {e}"
    except AttributeError as e:
        end = f"{type(e).__name__}: {e}"
    finally:
        sys.setrecursionlimit(old)
    return seen, end


class Get:
    def __getattr__(self, n):
        global seen
        seen += 1
        return getattr(self, n + "x"[:0])


class Always:
    def __getattribute__(self, n):
        global seen
        seen += 1
        return self.other


class Up:
    @property
    def far(self):
        global seen
        seen += 1
        return type(self)().far


class Down(Up):
    @property
    def far(self):
        global seen
        seen += 1
        return super().far


class Klass:
    """An object that stands for another one: the call `super(Down, self)` asks for its `__class__`, which makes the same call."""
    @property
    def __class__(self):
        global seen
        seen += 1
        return super(Down, self).far


class Meta(type):
    def __getattr__(cls, n):
        global seen
        seen += 1
        return getattr(cls, n)


class Made(metaclass=Meta):
    pass


mod = types.ModuleType("mod")


def asked(n):
    global seen
    seen += 1
    return getattr(mod, n)


mod.__getattr__ = asked


def by_super():
    try:
        super(Down, Klass()).far
    except TypeError as e:
        print("TypeError:", e)


for limit in (150, 1000, 5000):
    for name, run in {
        "__getattr__": lambda: Get().a, "__getattribute__": lambda: Always().a, "property": lambda: Up().far, "super": lambda: Down().far,
        "metaclass": lambda: Made.a, "module": lambda: mod.a, "__class__": by_super,
    }.items():
        print(limit, name, *reached(run, limit))


class Stands:
    """Here the call ends, and the lookup of `far` goes by the class that `__class__` says."""
    asked = 0

    @property
    def __class__(self):
        Stands.asked += 1
        return Lower


class Upper:
    who = "Upper"

    @property
    def far(self):
        return type(self).__name__, self.asked > 0


class Lower(Upper):
    who = "Lower"


print(super(Lower, Stands()).far, super(Lower, Stands()).who)

# methods of methods: `getattr` goes through each of them
f = "abc".upper
for _ in range(20000):
    f = types.MethodType(f, 1)
for n in ("__name__", "__doc__"):
    try:
        print(n, repr(getattr(f, n))[:40])
    except (AttributeError, RecursionError) as e:
        print(n, type(e).__name__, str(e)[:80])
while type(f) is types.MethodType:
    f = f.__func__
print(f())

# a long order of classes: `super` in each
C = type("C0", (), {"at": lambda self: 0})
for i in range(1, 300):
    ns = {}
    exec(f"class C{i}(C):\n    def at(self):\n        return super().at() + 1", {"C": C}, ns)
    C = ns[f"C{i}"]
print(C().at())
