# Methods and attributes written in the dict of a built-in class, as Odoo and `forbiddenfruit` do: through the memory of the view that `cls.__dict__`
# gives (`ctypes`), and through `gc.get_referents`. A plain assignment is refused.
import ctypes, functools, gc, string, sys, traceback, types
from ctypes import py_object, pythonapi

# compiled before anything is changed
def use(*args, **kw):
    return "{} {}".format(*args), "{a}".format_map(kw)
def add(l, x):
    l.append(x)
    return l
def missing(o):
    try: o.nam
    except AttributeError as e: return e

# ---- Odoo's way
class MappingProxy(ctypes.Structure):
    _fields_ = [("_", 2 * ctypes.c_void_p), ("mapping", ctypes.py_object)]
def patch(cls, attr, value):
    view = cls.__dict__
    names = MappingProxy.from_address(id(view)).mapping
    origin = names.get(attr)
    if value is None: del names[attr]
    else: names[attr] = value
    pythonapi.PyType_Modified(py_object(cls))
    return origin

try: str.format = len
except TypeError as e: print(e)
def format(*args, **kw): return "<" + origin(*args, **kw) + ">"
def format_map(self, m): return "{" + origin_map(self, m) + "}"
class S(str): pass
class T(str):
    def format(self, *args): return "T:" + super().format(*args)
origin, origin_map = patch(str, "format", format), patch(str, "format_map", format_map)
print(origin, origin_map)
def show():
    print(use(1, 2, a=3), "{}".format(1), str.format("{0}{0}", 1), "{a}".format_map({"a": 1}), S("{}").format(2), T("{}").format(3))
    print(list(map(str.format, ["a", "{}"], "xy")), getattr("{}", "format")(4), functools.partial("{}".format, 5)(), eval("'{}'.format(6)"))
    print(f"{1:>3}", "%s" % 1, "{}" + "", string.Formatter().format("{}", 1), "".join(["{}"]), __builtins__.format(1, "03"))
    for name in "format", "PyObject_CallMethod":
        if name == "format": f = pythonapi.PyObject_GetAttrString; f.restype = py_object; print(f(py_object("{}"), b"format")(7))
        else: f = pythonapi.PyObject_CallMethod; f.restype = py_object; print(f(py_object("{}"), b"format", b"i", 8))
show()
print(str.__dict__["format"] is str.format is vars(str)["format"], isinstance("".format, types.MethodType), "format" in dir(str))
print(patch(str, "format", origin) is format, patch(str, "format_map", origin_map) is format_map)
show()
print(type("".format).__name__, str.format is origin)

# a descriptor in the place of an attribute in C, with the functions that write the former one
member = AttributeError.obj
class Empty:
    def __get__(self, obj, owner=None): return member if obj is None else ""
    __set__ = member.__set__
    __delete__ = member.__delete__
class Point:
    name = 1
point = Point()
print(patch(AttributeError, "obj", Empty()) is member, AttributeError.obj is member)
e = missing(point)
print(repr(e.obj), member.__get__(e) is point, e.name, e)
e.obj = 5
print(repr(e.obj), member.__get__(e))
del e.obj
print(repr(e.obj), member.__get__(e))
e = AttributeError("text", name="nam", obj=point)
print(repr(e.obj), member.__get__(e) is point)
print(traceback.format_exception_only(missing(point)))
print(type(patch(AttributeError, "obj", member)).__name__, missing(point).obj is point)
print(traceback.format_exception_only(missing(point)))

# ---- the way of `forbiddenfruit`
class PyObject(ctypes.Structure): pass
PyObject._fields_ = [("ob_refcnt", ctypes.c_ssize_t), ("ob_type", ctypes.POINTER(PyObject))]
class SlotsProxy(PyObject):
    _fields_ = [("dict", ctypes.POINTER(PyObject))]
def names_of(cls):
    name = cls.__name__
    target = cls.__dict__
    proxy = SlotsProxy.from_address(id(target))
    namespace = {}
    pythonapi.PyDict_SetItem(py_object(namespace), py_object(name), proxy.dict)
    return namespace[name]
def curse(cls, attr, value):
    names = names_of(cls)
    old = names.get(attr)
    if old is not None: names["_c_" + attr] = old
    names[attr] = value
    pythonapi.PyType_Modified(py_object(cls))
def reverse(cls, attr):
    names = names_of(cls)
    old = names.pop("_c_" + attr, None)
    if old is None: del names[attr]
    else: names[attr] = old
    pythonapi.PyType_Modified(py_object(cls))

class Mine:
    def hello(self): return "Mine"
class Sub(Mine): pass
class L(list): pass
for cls, v in (int, 3), (list, [1]), (dict, {1: 2}), (tuple, (1, 2)), (Mine, Mine()), (float, 1.5), (set, {1}), (types.FunctionType, use):
    curse(cls, "mine", lambda self, *a: (type(self).__name__, *a))
    print(v.mine(), v.mine(1), cls.mine(v, 2), hasattr(cls, "mine"), "mine" in dir(v), end=" ")
    reverse(cls, "mine")
    print(hasattr(v, "mine"), hasattr(cls, "mine"))
curse(object, "kind", property(lambda self: type(self).__name__))
print((1).kind, [].kind, "".kind, Sub().kind, type(None.kind).__name__, use.kind, L().kind, (lambda: 0).kind)
reverse(object, "kind")
print([hasattr(x, "kind") for x in (1, [], "", Sub(), None)])
curse(Mine, "hello", lambda self: "cursed " + self._c_hello())
print(Mine().hello(), Sub().hello())
reverse(Mine, "hello")
print(Mine().hello(), Sub().hello(), hasattr(Mine, "_c_hello"))
curse(int, "double", classmethod(lambda cls, x: (cls.__name__, 2 * x)))
curse(int, "half", staticmethod(lambda x: x / 2))
print(int.double(2), True.double(3), (5).half(6))
reverse(int, "double"); reverse(int, "half")

# a method that the interpreter calls in a shorter way
seen = []
curse(list, "append", lambda self, x: (seen.append(x) if self is not seen else self._c_append(x)))
a = add([], 1); b = [x for x in "ab"]; L().append(2)
print(a, b, seen)
reverse(list, "append")
print(add([], 1), list.append, hasattr([], "_c_append"))

# ---- the dict itself
names = gc.get_referents(str.__dict__)[0]
print(type(names), names["join"] is str.__dict__["join"], names is gc.get_referents(str.__dict__)[0], names is names_of(str))
print(names["__doc__"][:19], type(vars(int)["__doc__"]).__name__, "__doc__" in vars(type(None)))
names["shout"] = lambda self: self.upper() + "!"
pythonapi.PyType_Modified(py_object(str))
print("a".shout(), S("b").shout())
del names["shout"]
pythonapi.PyType_Modified(py_object(str))
print(hasattr("", "shout"))

# ---- identity of views
v, w = str.__dict__, str.__dict__
print(v is w, v is v, id(v) == id(v), id(v) != id(w), v == w)
many = [types.MappingProxyType({i: i}) for i in range(1000)]
ids = [id(m) for m in many]
print(len(set(ids)), ids == [id(m) for m in many], all(MappingProxy.from_address(i).mapping == m for i, m in zip(ids, many)))

# a view that ended does not keep its class
import weakref
gone = 0
def end(r):
    global gone
    gone += 1
refs = []
for i in range(2000):
    class C: x = bytearray(10)
    id(C.__dict__)
    refs.append(weakref.ref(C, end))
del C
gc.collect()
id(str.__dict__)
print(gone > 1000)
