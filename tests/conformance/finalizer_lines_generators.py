# The line that a finalizer sees in a generator.
import sys
class V:
    def __del__(s): print(sys._getframe(1).f_code.co_name, sys._getframe(1).f_lineno, end=" ")
def a():
    yield 1
    V()
def b():
    yield 1
    x = V()
    x = 1
    yield 2
    x = V()
    del x
def c():
    x = V()
    yield 1
    pass
def d():
    yield 1
    if 1:
        for i in 1, 2:
            V()
def e():
    for i in 1, 2:
        yield i
        V()
def f():
    x = V(); yield 1
    x = 1; yield 2
    try: V()
    finally: pass
def g():
    x = V(); yield 1
    return
for k in a, b, c, d, e, f, g:
    list(k()); print("|", k.__name__)
    for _ in k(): pass
    print("|", k.__name__)
