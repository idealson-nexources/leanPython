# Which built-in classes can be given parameters.
import types
def f(): yield
async def g(): yield
async def h(): pass
c = h()
for v in (f(), g(), c, h, f, reversed([]), enumerate([]), iter([]), map(int, []), slice(0), range(0), zip(), super, property(), {}.keys(), memoryview(b"")):
    k = v if isinstance(v, type) else type(v)
    try: print(k.__name__, k[int], k[int].__origin__ is k)
    except TypeError as e: print(k.__name__, "TypeError:", e)
    print(hasattr(k, "__class_getitem__"), "__class_getitem__" in vars(k))
c.close()
