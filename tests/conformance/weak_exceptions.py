# A weak reference to an exception does not keep it alive, whatever way leads from the exception to itself: its arguments, its traceback (a variable of a function
# where it passed), its cause. The common case in a server is a handler that keeps the error in a variable. It stays as long as something else has it.
import gc
import sys
import weakref

gc.disable()


class E(Exception): pass
class Slots(Exception): __slots__ = "me", "__weakref__"
class Stop(StopIteration): pass
class Key(KeyError): pass
class Os(OSError): pass
class Group(ExceptionGroup): pass
class Holder: pass


def attribute(x): x.me = x
def arguments(x): x.args = ([x],)
def in_a_tuple(x): x.args = (1, (2, [{"error": x}]))
def raised(x):
    try: raise x
    except Exception as e: keep = e
def deeper(x):
    def inner(n):
        if n: inner(n - 1)
        else: raise x
    here = Holder()
    try: inner(5)
    except Exception as e: here.error = e
def cause(x):
    try: raise x from ValueError(x)
    except Exception: pass
def context(x):
    y = KeyError([x])
    try:
        try: raise y
        except KeyError: raise x
    except Exception: pass
def note(x):
    x.add_note("a note"); x.__notes__.append(x)
def own_traceback(x):
    try: 1 / 0
    except ZeroDivisionError as e: x.__traceback__ = e.__traceback__; tb = x
def generator(x):
    def g():
        try: yield
        except Exception as e: kept = e; yield
    it = g(); next(it); it.throw(x); x.it = it

many = 50
for make in E, Slots, lambda: Os(2, "no", "file"), lambda: Group("several", [E(), ValueError()]), lambda: Stop([]), lambda: Key("k"):
    name = type(make()).__name__
    for way in attribute, arguments, in_a_tuple, raised, deeper, cause, context, note, own_traceback, generator:
        refs, told = [], []
        for i in range(many):
            x = make()
            way(x)
            refs.append(weakref.ref(x, told.append))
        del x
        before = sum(r() is not None for r in refs)
        gc.collect()
        print(name, way.__name__, before, "then", sum(r() is not None for r in refs), "told", len(told))
print(sys.exception())

# still there while something else has it, and whole
def kept(way):
    x = E("text"); way(x)
    return x, weakref.ref(x)
for way in raised, deeper, cause, context, generator:
    x, r = kept(way); gc.collect(); gc.collect()
    tb, n = x.__traceback__, 0
    while tb: n += 1; tb = tb.tb_next
    print(way.__name__, r() is x, x.args, n, end=" "); del x; gc.collect(); print(r())

# only the function's frame has it, by its traceback
def frame():
    x = E("of a frame")
    try: raise x
    except E as e: tb = e.__traceback__
    return tb, weakref.ref(x)
tb, r = frame(); gc.collect(); print(r()); print(tb.tb_frame.f_locals["x"] is r()); del tb; gc.collect(); print(r())

# tables of weak references
def tables():
    keys, values, all_ = weakref.WeakKeyDictionary(), weakref.WeakValueDictionary(), weakref.WeakSet()
    for i in range(many):
        x = E(i); raised(x); keys[x] = i; values[i] = x; all_.add(x)
        if i % 10 == 0: some.append(x)
    return keys, values, all_
some = []  # their traceback leads to the function that made them, whose variable has the last one
t = tables(); gc.collect(); print(*map(len, t), sorted(x.args[0] for x in t[2]))
del some[1:]; gc.collect(); print(*map(len, t), list(t[1]))

# a server: the last error of each connection
class Connection:
    seen = weakref.WeakSet()
    def handle(self, n):
        try: self.read(n)
        except E as e: self.error = e; self.seen.add(e)
    def read(self, n):
        data = bytearray(1000)
        raise E(self, n)
gc.enable(); most = 0
for i in range(3000):
    Connection().handle(i)
    if i % 500 == 499: gc.collect(); most = max(most, len(Connection.seen))
print("errors left:", most)
