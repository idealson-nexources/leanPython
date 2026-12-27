# (python -P: greenlet.py beside this one is a program) when a function ends, in a greenlet and without one: the order in which its variables, its arguments and those of the call end
import functools
import sys

from greenlet import GreenletExit, getcurrent, greenlet

ended = []


class T:
    def __init__(self, name):
        self.name = name

    def __del__(self):
        ended.append(self.name)


class Stop(Exception):
    pass


def back():
    parent = getcurrent().parent
    if parent is not None:
        parent.switch()


def one(a):
    x = T("x")
    y = T("y")
    back()


def two(a, b):
    x = T("x")
    back()


def rest(*args, **named):
    x = T("x")
    back()


def deleted(a):
    x = T("x")
    del a
    ended.append("del a")
    back()


def raises(a):
    x = T("x")
    back()
    raise Stop


def nested(a):
    x = T("x")
    one(T("inner a"))


def catches(a):
    x = T("x")
    try:
        back()
    except GreenletExit:
        ended.append("caught")


def cell(a):
    x = T("x")
    f = lambda: (a, x)
    back()


class C:
    def method(self, a):
        x = T("x")
        back()


def args(f):
    return [T(n) for n in ("ab" if f in (two, rest) else "a")]


def show(how, f):
    print(f"{getattr(f, '__name__', 'partial'):8} {how:9}", *ended)
    ended.clear()


for f in one, two, rest, deleted, raises, nested, catches, cell, C().method, functools.partial(two, T("bound")):
    make = (lambda f=f: args(f)) if type(f) is not functools.partial else lambda: [T("a")]
    # the function alone; a bound method called with a star has another order here (docs/next-language.md)
    if type(f) is not type(C().method):
        try:
            f(*make())
        except Stop:
            pass
        show("plain", f)
    # it goes on to its end
    g = greenlet(f)
    g.switch(*make())
    ended.append("|")
    try:
        g.switch()
    except Stop:
        pass
    ended.append("|")
    del g
    show("finished", f)
    # left where it waits
    g = greenlet(f)
    g.switch(*make())
    ended.append("|")
    del g
    show("dropped", f)
    # an exception from outside
    g = greenlet(f)
    g.switch(*make())
    ended.append("|")
    try:
        g.throw(Stop)
    except Stop:
        pass
    ended.append("|")
    del g
    show("thrown", f)
    g = greenlet(f)
    g.switch(*make())
    ended.append("|")
    g.throw()
    ended.append("|")
    del g
    show("exit", f)
    if f is rest:
        g = greenlet(f)
        g.switch(*make(), k=T("k"))
        ended.append("|")
        g.switch()
        del g
        show("named", f)
# not left for the end of the program (docs/next-language.md)
del f, make
print("ok greenlet_order")
