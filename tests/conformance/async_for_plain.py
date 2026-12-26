"""`async for` over objects whose `__anext__` gives a coroutine, a generator, an object with `__await__`, everywhere it can be written."""
import asyncio, sys, types, warnings
warnings.simplefilter("ignore")

class Items:
    def __init__(self, n): self.n = n; self.i = 0
    def __aiter__(self): return self
    def step(self):
        self.i += 1
        if self.i > self.n: raise StopAsyncIteration
        return self.i

class Coroutine(Items):
    async def __anext__(self):
        await asyncio.sleep(0)
        return self.step()

class Generator(Items):
    @types.coroutine
    def __anext__(self):
        yield
        return self.step()

class Awaitable(Items):
    def __anext__(self):
        me = self
        class A:
            def __await__(self):
                yield
                return me.step()
        return A()

class Future(Items):
    def __anext__(self):
        f = asyncio.get_running_loop().create_future()
        try: f.set_result(self.step())
        except StopAsyncIteration as e: f.set_exception(e)
        return f

class Wrong(Items):
    def __anext__(self): return 5

async def agen(o):
    async for x in o: yield x
    else: yield "end"

async def both(o):
    async for x in o:
        got = yield await asyncio.sleep(0, x)
        if got: yield got

async def function(o):
    out = []
    async for x in o: out.append(x)
    return out

async def comprehension(o): return [x async for x in o if x != 2]
async def expression(o): return [x async for x in (y * 2 async for y in o)]
async def within(o):
    async for x in o: yield [z async for z in type(o)(x)]
async def main():
    for c in Coroutine, Generator, Awaitable, Future, Wrong:
        for name, f in (("agen", lambda o: function(agen(o))), ("function", function), ("comprehension", comprehension), ("expression", expression), ("within", lambda o: function(within(o))), ("both", lambda o: function(both(o)))):
            try: r = await f(c(3))
            except Exception as e: r = type(e).__name__ + ": " + str(e)
            print(c.__name__, name, r)
    g = both(Coroutine(2))
    print(await g.__anext__(), await g.asend("sent"), await g.__anext__())
    try: await g.athrow(KeyError("k"))
    except KeyError as e: print("thrown", e)
    g = agen(Coroutine(2)); print(await anext(g)); await g.aclose()
    print(await anext(g, "closed"))
    print(await anext(Coroutine(0), "none"))

asyncio.run(main())
sys.settrace(lambda *a: None)
asyncio.run(main())
sys.settrace(None)

async def c(): pass
def plain(x): yield from x
@types.coroutine
def marked(x): return (yield from x)
x = c()
try: list(plain(x))
except TypeError as e: print(e)
print(list(marked(x)))
for s in "async def f():\n yield from c()", "async def f():\n yield 1\n yield from c()":
    try: compile(s, "x", "exec")
    except SyntaxError as e: print(e)
