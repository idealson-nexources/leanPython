# The size of a generator counts its variables and its stack; `_uuid` works however it is imported
import importlib.util
import sys


def none():
    yield 1


def several(a, b, c, d):
    yield 1
    e = [a, (b, c)]


def outer():
    z = 1

    def inner(q):
        w = 2
        yield z, w, q
        k = lambda: w

    return inner


async def coroutine(a):
    b = [a, await a]


async def asynchronous(a):
    yield a


c = coroutine(1)
for x in none(), several(1, 2, 3, 4), outer()(1), c, asynchronous(1):
    print(type(x).__name__, sys.getsizeof(x), x.__sizeof__())
c.close()

sys.modules.pop("_uuid", None)
spec = importlib.util.find_spec("_uuid")
module = importlib.util.module_from_spec(spec)
spec.loader.exec_module(module)
data, status = module.generate_time_safe()
print(module.has_uuid_generate_time_safe, type(data), len(data), data[6] >> 4, status in (0, -1))
import uuid

sys.modules["_uuid"] = module
print(uuid.uuid1().version)
