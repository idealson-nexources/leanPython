# `*args: *b`: `b` is unpacked into exactly one item
import traceback


def show(src, **names):
    line = src.splitlines()[-1]
    try:
        exec(src, names)
        print(line, "->", names["g"].__annotations__)
    except Exception as e:
        print(line, "->", type(e).__name__, e)


class Raises:
    def __iter__(self):
        print("iter")
        return self

    def __next__(self):
        print("next")
        raise KeyError(1)


def gen(n):
    print("start")
    try:
        for i in range(n):
            yield i
    finally:
        print("closed")


for b in (), (1,), (1, 2), [], [3], "x", "xy", 5, None, {4: 5}, iter([7]), iter([]), range(1), range(2), gen(0), gen(1), gen(2), Raises():
    print(type(b).__name__)
    show("def g(*args: *b): pass", b=b)
show("def g(a: int, *args: *b, c: str = 1) -> 5: pass", b="z")
show("async def g(*args: *b): pass", b=(1, 2))
show("from __future__ import annotations\ndef g(*args: *b): pass", b=5)
show("def g[*Ts](*args: *Ts): pass")
b = 1, 2
try:
    def g(a: int,
          *args: *b, c: str = 1): pass
except ValueError as e:
    print(traceback.extract_tb(e.__traceback__)[0].line)
