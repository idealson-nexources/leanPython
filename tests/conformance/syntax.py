def m(v):
    match v:
        case 0: return "zero"
        case 1 | 2: return "small"
        case int(n) if n > 100: return f"big {n}"
        case int(): return "int"
        case str() as s: return "str " + s
        case []: return "empty"
        case [x]: return f"one {x}"
        case [x, *rest]: return f"{x} then {rest}"
        case {"k": k, **r}: return f"map {k} {r}"
        case P(x=0, y=y): return f"P0 {y}"
        case P(a, b): return f"P {a} {b}"
        case None: return "none"
        case _: return "other"
class P:
    __match_args__ = ("x", "y")
    def __init__(self, x, y): self.x = x; self.y = y
print([m(v) for v in (0, 2, 500, 50, "s", [], [1], [1, 2, 3], {"k": 1, "z": 2}, P(0, 1), P(3, 4), None, 1.5)])
i = 0
while i < 5:
    i += 1
    if i == 2: continue
    if i == 4: break
else: print("never")
print(i)
for a, (b, c) in [(1, (2, 3))]: print(a, b, c)
else: print("for-else")
def f(a, /, b, *, c): return a, b, c
print(f(1, b=2, c=3))
for bad in (lambda: f(1, 2), lambda: f(1, 2, 3), lambda: f(), lambda: f(a=1, b=2, c=3), lambda: f(1, 2, c=3, d=4)):
    try: bad()
    except TypeError as e: print(e)
x = [1, 2, 3]; x[0], x[1] = x[1], x[0]; print(x); del x[0]; print(x)
def ann(a: int, b: "str" = "x") -> list[int]: "doc"; return [a]
print(ann.__annotations__, ann.__doc__, ann.__name__, ann.__defaults__)
y: int = 5; z: str
print(y, (lambda *a, **k: (a, k))(1, b=2), *[1, 2], sep="-", end="!\n")
print(1 if y > 3 else 0, not y, y is not None, y not in [1], [1, 2][True])
def gen[T](x: T) -> T: return x
type Alias = int | str
print(gen(1), Alias.__name__, isinstance(1, int | str))
class Box[T]:
    def __init__(self, v: T): self.v = v
print(Box[int](3).v)
async def co(x):
    return x + 1
async def main():
    r = await asyncio.gather(co(1), co(2))
    async with ACtx() as c: print("in", c)
    async for v in agen(): print(v)
    print([v async for v in agen()])
    return r
class ACtx:
    async def __aenter__(self): print("aenter"); return 1
    async def __aexit__(self, *a): print("aexit")
async def agen():
    yield 1
    await asyncio.sleep(0)
    yield 2
import asyncio
print(asyncio.run(main()))
async def worker(n, log):
    for i in range(2):
        log.append((n, i)); await asyncio.sleep(0)
async def inter():
    log = []
    await asyncio.gather(worker("a", log), worker("b", log)); return log
print(asyncio.run(inter()))
exec("q = 1 + 1"); print(q, eval("q * 3"))
if (n := 10) > 5: print(n)
print(__name__); lst = [1, 2, 3]; lst[1] += 5; print(lst); pass; ...
print("a" if False else "b", [[1, 2], [3]][0][1], {"a": [1]}["a"][0], (1, 2)[-1])
assert True
print([(i, j) for i in range(3) for j in range(i)], {i % 2 for i in range(5)}, {i: i for i in range(2)})
