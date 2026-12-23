# What a suspended generator shows of itself, how it ends, and what becomes of StopIteration.
import sys
import traceback


def state(g, kind="gi"):
    f = getattr(g, kind + "_frame")
    if f is None:
        return "ended"
    d = getattr(g, kind + "_yieldfrom" if kind == "gi" else kind + "_await")
    return f.f_lineno - f.f_code.co_firstlineno, sorted(f.f_locals.items(), key=lambda p: p[0]), f.f_back, type(d).__name__


def steps(a):
    for i in range(2):
        try:
            if i:
                x = yield a
            else:
                yield from [i, a]
        finally:
            b = i
    while a:
        a -= 1
        if a == 1:
            continue
        yield (yield a)
    else:
        c = "else"
        yield c


g = steps(3)
print(state(g))
for v in g:
    print(v, state(g))
print(state(g))


class A:
    def __init__(self, bad=False):
        self.bad = bad

    def __await__(self):
        yield "a"
        if self.bad:
            raise RuntimeError("x")


async def comp(outer, bad):
    if outer:
        i = "o"
    try:
        [await A(bad and i == 1) for i in range(3)]
    except RuntimeError:
        pass
    await A()


for outer in False, True:
    for bad in False, True:
        c = comp(outer, bad)
        try:
            while True:
                c.send(None)
                print(outer, bad, c.cr_frame.f_locals.get("i", "-"), state(c, "cr")[0])
        except StopIteration:
            pass


# StopIteration: raised inside, thrown in, thrown into something that has no `throw`
def inner():
    raise StopIteration(1)
    yield


def caught():
    try:
        yield 1
    except StopIteration as e:
        yield "caught", e.value


class It:
    def __iter__(self):
        return self

    def __next__(self):
        return 5


def delegates():
    r = yield from It()
    yield "after", r


def show(f, *a):
    try:
        print(f(*a))
    except BaseException as e:
        print(type(e).__name__, e, type(e.__cause__).__name__, [t.name for t in traceback.extract_tb(e.__traceback__)])


show(next, inner())
show(inner().throw, StopIteration(2))
g = caught(); next(g); show(g.throw, StopIteration(3))
g = delegates(); next(g); show(g.throw, StopIteration(4)); show(g.throw, ValueError("v")); show(next, g)


# dropped generators end at once, also those that keep an exception
class D:
    def __del__(self):
        print("del")


def keeps():
    d = D()
    try:
        try:
            yield 1
        except ValueError as e:
            kept = e
        yield 2
    finally:
        print("finally")


g = keeps(); next(g)
print(g.throw(ValueError()))
del g
print("dropped")


def ignores():
    try:
        yield 1
    except GeneratorExit:
        yield 2


sys.unraisablehook = lambda u: print("unraisable", type(u.exc_value).__name__, u.exc_value)
g = ignores(); next(g)
del g
g = ignores(); next(g); show(g.close); show(next, g)


# a frame that is kept
def running():
    f = sys._getframe()
    yield f
    yield f.f_back is not None, f.f_lineno - f.f_code.co_firstlineno


g = running()
f = next(g)
print(f is g.gi_frame, f.f_back, next(g), f.f_back)
g.close()
print(g.gi_frame, sorted(f.f_locals))
f.clear()


# the context of what is thrown into a delegate; variables of a frame that is cleared
def sub():
    try:
        yield 5
    except KeyError as e:
        yield repr(e.__context__)


def handling():
    try:
        yield 0
    except GeneratorExit:
        yield from sub()


g = handling(); next(g); g.throw(GeneratorExit())
print(g.throw(KeyError()))


def var():
    v = 1
    yield v


g = var(); next(g); f = g.gi_frame
f.clear(); print(g.gi_frame, f.f_locals, list(g))
f.clear(); print(f.f_locals)
