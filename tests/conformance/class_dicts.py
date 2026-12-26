# what the dicts of built-in classes hold, and which attributes their instances have not
import datetime, _ctypes, ctypes, collections, contextvars, weakref
d = datetime.date(2020, 1, 2)
def show(f):
    try: print(f())
    except Exception as e: print(type(e).__name__, e)
show(lambda: d.__module__); show(lambda: datetime.date.__module__); show(lambda: "__module__" in vars(datetime.date))
show(lambda: (ctypes.c_int * 3)(1, 2, 3).__buffer__(0)[1]); show(lambda: ctypes.c_int(5).__buffer__(0).format)
show(lambda: collections.OrderedDict.__iter__); show(lambda: weakref.ref.__lt__); show(lambda: contextvars.Context.__module__)
show(lambda: contextvars.Context().__module__); show(lambda: datetime.date.__getattribute__); show(lambda: setattr(datetime.date, "x", 1)); show(lambda: weakref.ref.__module__); show(lambda: datetime.date)
show(lambda: (lambda: 0).__code__.__lt__(3)); show(lambda: setattr(collections.OrderedDict, "x", 1)); show(lambda: setattr(contextvars.Token, "x", 1))
import types, inspect, pickle, _decimal, _datetime, _ctypes as C
static = [collections.OrderedDict, contextvars.Context, contextvars.ContextVar, contextvars.Token, C.Array, C.CFuncPtr, C.Structure, C.Union, C._Pointer, C._SimpleCData, datetime.date, datetime.datetime, datetime.time, datetime.timedelta, datetime.timezone, datetime.tzinfo, pickle.PickleBuffer, weakref.ProxyType, weakref.CallableProxyType, weakref.ref]
for c in static: print(c, c.__module__, "__module__" in vars(c), type(c.__doc__).__name__)
code = (lambda: 0).__code__
order = "__lt__", "__le__", "__gt__", "__ge__", "__ne__"
for c in collections.OrderedDict, contextvars.Context, weakref.ref, types.CodeType, types.MethodType: print(c, [n for n in order if n in vars(c)], [n for n in ("__iter__", "__setitem__", "__getattribute__", "__hash__") if n in vars(c)])
for c in types.CodeType, types.FrameType, types.CoroutineType, types.AsyncGeneratorType, types.BuiltinFunctionType, types.ModuleType, types.MethodWrapperType, types.WrapperDescriptorType, types.MemberDescriptorType:
    print(c.__name__, sorted((n, type(v).__name__) for n, v in vars(c).items() if type(v).__name__.endswith("t_descriptor") or type(v).__name__ == "member_descriptor"))
class D(collections.OrderedDict):
    def __iter__(self): return iter(["mine"])
    def __setitem__(self, k, v): super().__setitem__(k, v + 1)
d = D(a=1); d["b"] = 2; print(list(d), dict(d), d); d.update(c=5); print(d)
o = collections.OrderedDict(a=1); o["b"] = 2; o.move_to_end("a"); print(o, list(o), list(o.keys().__iter__()), list(o.items().__reversed__()), o < 5 if False else "")
class W(weakref.ref): pass
print(W.__module__, W(D).__module__, isinstance(d, collections.OrderedDict))
class E(datetime.date):
    def __getattribute__(self, n): return "got " + n if n == "zz" else super().__getattribute__(n)
e = E(2020, 1, 2); print(e.zz, e.year, e, E.__module__, e.__module__)
x = decimal_context = _decimal.Context(prec=5); x.prec = 7; print(x.prec); show(lambda: setattr(x, "nothing", 1)); show(lambda: delattr(x, "prec")); show(lambda: x.nothing)
print([a.name for a in inspect.classify_class_attrs(datetime.tzinfo) if a.defining_class is datetime.tzinfo])
print(pickle.loads(pickle.dumps(o)), pickle.loads(pickle.dumps(datetime.date(2020, 1, 2))))
