from fetch import Base, Child, Nest, get, str as cstr, meth

def show(name, f, *a):
    try: r = f(*a)
    except BaseException as e: r = f"{type(e).__name__}: {e} {type(e.__context__).__name__}"
    print(name, r)

class Sub(Child): pass
class Own(Base):
    v = "class"
    def __str__(self): return "own"
    def m(self, x): return "own m"
class Prop(Base):
    @property
    def v(self): return "property"
    def __getattr__(self, n): return "getattr " + n
class Text(str): pass

for c in Base, Child, Sub, Own, Prop:
    print("--", c.__name__)
    o = c("text")
    for n in "v", "named", "bad", "worse", "unread", "m", "none", 5, Text("v"):
        show(repr(n), lambda: get(o, n) if n != "m" else callable(get(o, n)))
        show("meth", meth, o, n, 1)
        show("same", lambda: getattr(o, n) if n != "m" else o.m(2))
    for v in "text", None, 5, Text("t"), b"b":
        show("str", cstr, c(v)); show("str()", str, c(v)); show("type", lambda: type(cstr(c(v))).__name__)
    if c in (Sub, Own, Prop):
        o.__dict__["v"] = "instance"; o.__dict__["m"] = lambda x: "instance m"
        show("dict", get, o, "v"); show("dict", meth, o, "m", 3)

print("-- changed later")
o = Sub("x"); show("v", get, o, "v")
Sub.v = 1; show("v", get, o, "v")
del Sub.v; show("v", get, o, "v")
Sub.__str__ = lambda s: "new"; show("str", cstr, o)
del Sub.__str__; show("str", cstr, o)
Sub.v = Base.__dict__["named"]; show("moved", get, o, "v")

x = Nest("deep")
for i in range(50): x = Nest(x)
show("nested", cstr, x)
show("str of str", cstr, "a"); show("int", cstr, 10**30); show("class", cstr, Base)
