import refuse


class C:
    pass


class S:
    __slots__ = ()


def until(make, n):
    "How many objects can be made with `n` blocks."
    kept = [None] * 50
    i = 0
    refuse.put(n)
    try:
        while i < 50:
            kept[i] = make()
            i += 1
    except MemoryError as e:
        refuse.off()
        return i, type(e).__name__
    refuse.off()
    return i, "all"


print("with attributes", until(C, 0), until(C, 10), until(C, 11))
print("without", until(S, 0), until(S, 10))
refuse.put(0)
try:
    compile("1", "", "eval")
except MemoryError:
    refuse.off()
    print("nothing compiled")
print(C().__class__.__name__, "again")


# --- a change of a type is told once until something is looked up in it ---

def step(what):
    print(what, [t.__name__ for t in refuse.seen])
    refuse.seen.clear()


class A:
    x = 1


class B(A):
    pass


refuse.watch(A)
A.x = 2; A.y = 3; step("two changes")
A.x; A.x = 4; A.x; A.x = 5; step("with searches")
B.x; A.x = 6; step("search in a subclass")
A.x = 7; step("none since")
A().x; A.x = 8; step("search for an instance")
A.nothing = 1; step("none since")
hasattr(A, "zz"); A.x = 9; step("search for what is not there")
refuse.watch(B)
A.x; A.x = 10; step("both are watched")
B.x; A.x = 11; step("search in the subclass")
A.x; B.x = 1; step("the subclass was not looked at")
B.x; B.x = 2; step("it was")
for i in range(3):
    A.x
    A.x = i
step("in a loop")
print(A.x, B.x)


# --- types without tp_new: only C code makes their instances ---

for t, base, args in (refuse.Plain, object, ()), (refuse.Tuple, tuple, ([1, 2],)):
    o = refuse.make(base, t, args)
    print(type(o), isinstance(o, tuple) and o)
    for f in (lambda: t(*args), lambda: base.__new__(t, *args), lambda: t.__new__(t, *args)):
        try:
            print(type(f()))
        except TypeError as e:
            print(e)
