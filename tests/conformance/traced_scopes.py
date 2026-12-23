# scopes that see a class, run while a trace function is set; what a closure's cells refer to
import gc
import sys


def make():
    X = str

    class P:
        X = int

        def method[T](self, a: T, b=5) -> X:
            return a, b

        def bounded[T: X](self): pass

        class Inner[T: (X, bytes)]: pass

        type Alias = X
        type Generic[T] = dict[T, X]

    return (P().method(3), P.method.__annotations__["return"], P.bounded.__type_params__[0].__bound__,
            P.Inner.__type_params__[0].__constraints__, P.Alias.__value__, P.Generic.__value__)


for trace in None, lambda *args: None, None:
    sys.settrace(trace)
    try:
        print(make())
    finally:
        sys.settrace(None)


def outer(x):
    def inner():
        return x
    return inner


cell = outer([1]).__closure__[0]
print(gc.get_referents(cell), gc.get_referents(cell, cell))
print(any(x is cell for x in gc.get_referrers(cell.cell_contents)))
