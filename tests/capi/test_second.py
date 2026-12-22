import second, sys, warnings, importlib.util, types

def t(f, *a, **k):
    try:
        r = f(*a, **k)
        print(f.__name__, "->", type(r).__name__, r)
    except BaseException as e:
        print(f.__name__, "!", type(e).__name__, e.args, e, {n: getattr(e, n, None) for n in ("name", "path", "filename", "filename2", "errno")})

print(second.__name__, second.__doc__, second.Error, second.Error.__mro__, second.Doc, second.Doc.__doc__, second.Doc.x, second.Doc.__module__, second.Doc.__bases__)
t(second.errno_, 2)
t(second.errno_, 2, "file")
t(second.errno_, 13, b"a", "b")
t(second.errno_, 0)
t(second.own)
t(second.own)
t(second.noimport)
t(second.none)
for mode in "always", "error":
    with warnings.catch_warnings(record=True) as w:
        warnings.simplefilter(mode)
        t(second.warn, 1)
        for x in w:
            print(x.category.__name__, x.message, x.filename.rpartition("/")[2], x.lineno)
print(second.handled())
try:
    1 / 0
except ZeroDivisionError as e:
    x = second.handled()
    print(x[1] is e, x)
print(second.handled())
class Finder:
    def find_spec(self, name, path=None, target=None):
        if name == "second_helper":
            print("handled inside:", repr(sys.exception()))
sys.meta_path.insert(0, Finder())
t(second.with_handled, KeyError("given"), second, None)
print(sys.exception())
t(second.fetch)
hook = sys.unraisablehook
sys.unraisablehook = lambda u: print("unraisable", u.exc_type, u.exc_value, u.err_msg, u.object)
t(second.unraisable, [1])
sys.unraisablehook = hook
sys.excepthook = lambda *a: print("hook", a)
t(second.print)
print(sys.last_type, sys.last_value, sys.last_exc)
r = second.imports()
print(r[0].__name__, r[1], r[1] is sys.modules["second_made"], r[2], r[3].__name__, r[4] == int.from_bytes(importlib.util.MAGIC_NUMBER, "little"))
t(second.missing)
m = second.run("second_code", compile("x = __name__", "code.py", "exec"))
print(m.x, m.__file__, m is sys.modules["second_code"])
t(second.run, "second_bad", compile("1/0", "bad.py", "exec"))
print("second_bad" in sys.modules)
t(second.marshal, (1, "a", [None, 2.5], {"k": b"v"}))
t(second.marshal, object)
# another module of the same definition has its own state
spec = importlib.util.spec_from_file_location("second", second.__file__)
again = importlib.util.module_from_spec(spec)
print(hasattr(again, "Error"))
spec.loader.exec_module(again)
print(again is second, again.Error is second.Error, isinstance(again, types.ModuleType))
t(again.own)
t(second.own)
importlib.reload(second)
t(second.own)
try:
    importlib.util.module_from_spec(importlib.util.spec_from_file_location("other", second.__file__))
except ImportError as e:
    print(e, e.name, e.path == second.__file__)
