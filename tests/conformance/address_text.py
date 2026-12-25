# The address in a repr is hex(id(x)), without zeros before it.
import _thread, re, sys, weakref


class A:
    def m(self): pass


def f(): yield


async def co(): pass


a, c = A(), co()
things = {"class": A, "instance": a, "function": f, "generator": f(), "coroutine": c, "code": f.__code__, "frame": sys._getframe(), "lock": _thread.allocate_lock(),
          "object": object(), "built-in": len, "bound built-in": [].append, "bound method": a.m, "slot": a.__init__, "weak reference": weakref.ref(a), "cell": (lambda: a).__code__}
for name, x in things.items():
    told = re.findall("0x[0-9a-f]+", object.__repr__(x))
    print(name, told == [hex(id(x))], all(t[2] != "0" for t in re.findall("0x[0-9a-f]+", repr(x))))
print([hex(id(a)) in repr(x) for x in (a, weakref.ref(a), a.m, a.__init__)], hex(id(c)) in repr(c), hex(id(f)) in repr(f))
c.close()
