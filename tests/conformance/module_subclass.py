import sys, types


class Sub(types.ModuleType):
    kind = "sub"

    @property
    def broken(self):
        raise AttributeError("from the property")


class Slotted(types.ModuleType):
    __slots__ = ("place",)


class Hook(types.ModuleType):
    def __getattribute__(self, name):
        return super().__getattribute__(name)


class Late(types.ModuleType):
    def __getattr__(self, name):
        raise AttributeError("mine " + name)


def show(what, f):
    try:
        print(what, "->", f())
    except Exception as e:
        print(what, type(e).__name__, e, getattr(e, "name", 0), getattr(e, "obj", 0) is not None)


def nameless(c):
    m = c("gone")
    del m.__dict__["__name__"]
    return m


def odd(c):
    m = c("odd")
    m.__name__ = 3
    return m


for c in (types.ModuleType, Sub, Slotted, Hook, Late):
    m = c("m")
    show(c.__name__ + " x", lambda: m.x)
    show(c.__name__ + " getattr", lambda: getattr(m, "x", "default"))
    show(c.__name__ + " hasattr", lambda: hasattr(m, "x"))
    show(c.__name__ + " object", lambda: object.__getattribute__(m, "x"))
    show(c.__name__ + " module", lambda: types.ModuleType.__getattribute__(m, "x"))
    show(c.__name__ + " del", lambda: delattr(m, "x"))
    show(c.__name__ + " nameless", lambda: nameless(c).x)
    show(c.__name__ + " odd", lambda: odd(c).x)
    show(c.__name__ + " call", lambda: m.x())
    m.__getattr__ = lambda name: ("hook", name)
    show(c.__name__ + " __getattr__", lambda: m.x)
    m.__getattr__ = 3
    show(c.__name__ + " __getattr__ 3", lambda: m.x)
show("broken", lambda: Sub("m").broken)
show("place", lambda: Slotted("m").place)
show("super", lambda: super(Sub, Sub("m")).x)
m = Sub("m")
m.__spec__ = types.SimpleNamespace(_initializing=True)
show("initializing", lambda: m.x)
sys.modules["modsub_made"] = Sub("modsub_made")


def take():
    from modsub_made import missing


show("from", take)
