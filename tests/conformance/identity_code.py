# The constants that a code object shows are the ones that run; which texts are interned; a slice nested deep is itself.
import marshal, sys


def interned(s):
    return s is sys.intern(("_" + s + "_")[1:-1])


for source in 'res = "str_value"', 'res = ("str_value",)', 'res = a in {"str_value"}', 'res = "str value"', 'res = "a\\0b"':
    c = compile(source, "?", "exec").co_consts[0]
    print(source, interned(c if type(c) is str else tuple(c)[0]))


def f(): return "str_v2", 1.5, 1000, b"xyz", (1, 2.5), "a b"
def g(): return "str_v2", 1.5, 1000, b"xyz", (1, 2.5), "a b"
def h(): x = 2000.5; return x
def k(): y = 2000.5; return y


print([a is b for a, b in zip(f(), f.__code__.co_consts[1])], f() is g(), f.__code__.co_consts is g.__code__.co_consts)
print(h() is h.__code__.co_consts[1], h() is k(), h.__code__.co_consts is k.__code__.co_consts)

text = "this is an interned string"
text = sys.intern(text)
other = "".join(["never", " interned"])
name = "".join(["some", "name"])
for s in text, other, name, "a", "\xe9", "\u0101":
    for version in 1, 2, 3, 4:
        data = marshal.dumps(s, version)
        print(data[:1], marshal.loads(data) is s, end=" ")
    print()
one, two = "".join(["x y", "z"]), "".join(["x y", "z"])
a = marshal.loads(marshal.dumps([one, one, two]))
print(a[0] is a[1], a[0] is a[2])

s = None
for _ in range(100000):
    s = slice(s)
print([s] == [s])
