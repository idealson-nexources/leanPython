# Iterators and views of built-in types refer to the instance of a subclass that they go through: it lives as long as they do
import weakref, gc, itertools, functools, operator, array, collections
log = []
def end(*a): log.append("del")
def mk(base, *args):
    class A(base):
        def __del__(self): log.append("del")
    A.__name__ = A.__qualname__ = base.__name__
    return A(*args)
def show(title, *r):
    print(title, *r, log[:]); log.clear()
def go(title, it):
    first = next(it, "nothing"); a = log[:]; rest = list(it); b = log[:]
    print(title, first, a, rest, b, end=" "); del it; print(log); log.clear()
D = {1: 2, 3: 4}
for n in "keys", "values", "items":
    v = getattr(mk(dict, D), n)(); show(n, v, len(v)); go(n, iter(v)); show("view kept"); del v; show("view gone")
    v = getattr(mk(collections.OrderedDict, D), n)(); show("ordered " + n, v, len(v)); go(n, iter(v)); go(n, reversed(v)); show("view kept"); del v; show("view gone")
v = mk(dict, D).keys(); show("mapping", type(v.mapping), dict(v.mapping)); show("ops", v & {1}, v | {9}, {1} - v, v == {1, 3}, 1 in v, v.isdisjoint([7]), v ^ {1}, v <= {1, 3, 4}); m = v.mapping; del v; show("mapping kept"); del m; show("mapping gone")
v = mk(dict, D).items(); show("ops", sorted(v & {(1, 2)}), (1, 2) in v, v == {(1, 2), (3, 4)}, repr(v)); del v; show("gone")
L = [1, 2]
for base, args in ((list, (L,)), (tuple, (L,)), (set, (L,)), (str, ("ab",)), (bytes, (b"ab",)), (bytearray, (b"ab",)), (collections.deque, (L,)), (array.array, ("b", L)), (collections.UserList, (L,))):
    n = base.__name__
    go(n, iter(mk(base, *args)))
    if base is not set: go("reversed " + n, reversed(mk(base, *args)))
    go("enumerate " + n, enumerate(mk(base, *args)))
    go("zip " + n, zip(mk(base, *args), "xyz"))
    go("map " + n, map(str, mk(base, *args)))
    go("filter " + n, filter(None, mk(base, *args)))
    go("chain " + n, itertools.chain(mk(base, *args), [5]))
    go("islice " + n, itertools.islice(mk(base, *args), 3))
    go("product " + n, itertools.product(mk(base, *args)))
    go("cycle " + n, itertools.islice(itertools.cycle(mk(base, *args)), 3))
    go("gen " + n, (x for x in mk(base, *args)))
    a, b = mk(base, *args); show("unpack " + n, a, b)
    show("list " + n, list(mk(base, *args)))
    show("comp " + n, [log[:] for x in mk(base, *args)])
    m = getattr(mk(base, *args), "__len__"); show("method " + n, m()); del m; show("method gone")
    f = functools.partial(operator.getitem, mk(base, *args) if base is not set else [1], 0); show("partial " + n, f()); del f; show("partial gone")
m = memoryview(mk(bytearray, b"abc")); show("memoryview", m[0], bytes(m)); it = iter(m); next(it); show("its iterator"); del it; m.release(); show("released"); del m; show("gone")
m = memoryview(mk(bytes, b"abc"))[1:]; show("slice", bytes(m)); del m; show("gone")
go("call", iter(iter(mk(list, L)).__next__, 2))
it = iter(mk(list, L)); print(it.__reduce__()[1], it.__length_hint__(), log); it.__setstate__(1); go("state", it)
it = iter(mk(dict, D)); print(it.__length_hint__(), type(it), log); go("hint", it)
r = weakref.ref(x := mk(set, L)); it = iter(x); del x; print(type(r()), next(it)); show("weak"); print(list(it), r()); show("weak end")
