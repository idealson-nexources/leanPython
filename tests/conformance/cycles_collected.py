# What is dropped in cycles is collected without being asked, whatever the kind of the objects that make them.
import gc, weakref

class Mark:
    def __init__(self): weakref.finalize(self, ended)
class Plain: pass
count = 0
def ended():
    global count; count += 1

def closure(m):
    def g(): return g, m
def lambda_(m): g = lambda: (g, m)
def class_(m):
    class A: mark = m
def generator(m):
    def f():
        y = yield; yield y, m
    g = f(); next(g); g.send(g)
def generator_closure(m):
    def f(): yield g, m
    g = f()
def coroutine(m):
    async def f(): return c, m
    c = f(); c.close(); c = f(); c.close()
    def h(): return h, m
def exception(m):
    try: raise ValueError(m)
    except ValueError as e: x = e
def list_(m): l = [m]; l.append(l)
def dict_(m): d = {0: m}; d[1] = d
def set_(m): s = set(); s.add(lambda: (s, m))
def instance(m): m.itself = m

kinds = closure, lambda_, class_, generator, generator_closure, coroutine, exception, list_, dict_, set_, instance

if __name__ == "__main__":
    for make in kinds:
        count = 0
        # CPython collects after 700 objects; an interpreter may wait for more, but not for ever
        for i in range(30):
            make(Mark())
            for k in range(20000): make(Plain() if make is instance else None)
            if count: break
        print(make.__name__, "collected" if count else "never collected"); gc.collect()
