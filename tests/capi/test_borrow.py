import copy, gc, os, subprocess, sys, weakref
# asked before anything of C is loaded
class Early: pass
class EarlyError(ValueError): pass
before = [id(c) for c in (ValueError, int, type, str, KeyError, Early, EarlyError)]
constants = {id(c): c for c in (None, True, False, ..., NotImplemented)}
import borrow

def churn():
    "Other objects, which would take the place of a block that was freed."
    for i in range(300): borrow.make([i], "m" + str(i)); borrow.make_descr(int); borrow.address("t" * i); borrow.address((i, i))

# a) what a function made by C was, when only Python has it
class Self: pass
for self in ([1], Self(), "text", (1, "a"), 5000, borrow, int, None, {2: 3}, borrow.make_capsule()):
    f = borrow.make(self, "somewhere")
    borrow.keep(0, f); churn()
    ok = borrow.call(1, 2)[0] is self, borrow.call(1)[1], borrow.call_any(3)[1], borrow.same(0, f)
    churn()
    print(type(self).__name__, ok, borrow.call(4)[0] is self, f.__name__, f.__module__, f(5)[1], f.__self__ is self)
f = borrow.make(); borrow.keep(0, f); churn(); print(borrow.call(), borrow.call_any(), borrow.same(0, f), f())
g = borrow.make_method(7, Self); borrow.keep(0, g); churn(); print(borrow.call_any(1, 2) == (7, Self, 2), borrow.same(0, g))
# an object that goes with its function
class Told:
    def __del__(self): print("the object ends")
f = borrow.make(Told()); borrow.keep(0, f); churn(); print(type(borrow.call()[0]).__name__); del f; print("after")
s = Told(); s.f = borrow.make(s); borrow.keep(0, s.f); churn(); print(borrow.call()[0] is s); del s; gc.collect(); print("after a cycle")
class Holder: pass
Holder.d = d = borrow.make_descr(Holder); borrow.keep(1, d); churn()
print(borrow.descr()[0] is Holder, borrow.descr()[1:], borrow.same(1, d), borrow.descr()[0] is Holder)
borrow.keep(1, dict.__dict__["get"]); churn(); print(borrow.descr(), borrow.same(1, dict.__dict__["get"]))
c = borrow.make_capsule(); borrow.keep(2, c); churn(); print(borrow.capsule(), borrow.same(2, c))
# what a module has
import string
string.a_list = [1, 2]; string.a_tuple = (1, [2]); string.a_float = 1.5
for n in "digits", "a_list", "a_tuple", "Template", "capwords":
    borrow.from_module("string", n); churn(); print(n, borrow.of_module() is getattr(string, n), borrow.same(3, getattr(string, n)))
borrow.from_module("string", "a_float"); churn(); print(borrow.of_module())
borrow.from_module("string", "digits"); churn(); print(borrow.text())

# b) `id()` of a class is its address
print(before[:5] == list(borrow.of_c()[i] for i in (0, 1, 2, 3, 4)))
print(before == [id(c) for c in (ValueError, int, type, str, KeyError, Early, EarlyError)], before == [borrow.address(c) for c in (ValueError, int, type, str, KeyError, Early, EarlyError)])
class Meta(type): pass
class Late(metaclass=Meta): x = 1
class LateError(Exception): pass
for c in Early, EarlyError, Late, LateError, Meta, Self, Holder, weakref.ref, OSError:
    print(c.__name__, borrow.at(id(c)) is c, id(c) == borrow.address(c), hex(id(c)) in object.__repr__(c), id(c) == id(copy.copy(c)))
print(all(borrow.at(i) is c for i, c in constants.items()), all(borrow.address(c) == i == id(c) for i, c in constants.items()))
for e in ValueError, LateError, EarlyError:
    borrow.address(e)
    try: borrow.raise_at(id(e))
    except e as x: print(repr(x))
# a class has one address from the first question to its end, whoever asks and whatever its metaclass
class Wider(borrow.Wide): pass
class Widest(Wider, Meta): pass
for meta in borrow.Wide, Wider, Widest:
    first = [meta("C%d" % i, (), {}) for i in range(50)]; told = [id(c) for c in first]; churn()
    print(meta.__name__, meta.__basicsize__ - type.__basicsize__, meta.__itemsize__ - type.__itemsize__, [c.room() for c in first] == told == [borrow.address(c) for c in first] == [id(c) for c in first], len(set(told)))
seen, todo = {}, [object]
while todo:
    c = todo.pop()
    if c not in seen: seen[c] = id(c); todo += type.__subclasses__(c)
print([c for c, i in seen.items() if not borrow.address(c) == i == id(c) or borrow.at(i) is not c], hash(Late) == hash(Late), {Late: 1}[Late])
ids = {id(c): c for c in (Early, Late, int, Self)}; print(ids[id(Late)] is Late, ids[id(int)] is int, len(ids))

# neither keeps anything
def size():
    gc.collect()
    if sys.platform == "darwin": return int(subprocess.check_output(["ps", "-o", "rss=", "-p", str(os.getpid())])) * 1024
    with open("/proc/self/statm") as f: return int(f.read().split()[1]) * 4096
def functions(n):
    for i in range(n): borrow.keep(0, borrow.make([i], "m"))
def classes(n):
    for i in range(n): id(type("C", (), {}))
for f, n in (functions, 100000), (classes, 100000):
    f(n // 4); a = size(); f(n); b = size()
    print(f.__name__, "grew" if b - a > 20 << 20 else "stays", *([b - a] if b - a > 20 << 20 else []))
