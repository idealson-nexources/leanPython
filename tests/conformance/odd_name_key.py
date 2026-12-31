# A dict of names that has a key of a subclass of str, equal to nothing, beside the plain name:
# the interpreter reads and writes the plain one, whatever other dicts were asked before.
class Odd(str):
    __hash__ = str.__hash__

    def __eq__(self, other):
        return False


def names():
    return {Odd('__name__'): 'odd', '__name__': 'plain', Odd('f'): 'odd'}


ns = names()


def made():
    exec("def f(): pass\nclass K: pass", ns)
    return ns['f'].__module__, ns['K'].__module__


print(made())
for i in range(3):
    exec("def g(): return __name__\nclass Q: pass\nx = g()", {'a': 1, '__name__': 'z'})
    print(made(), [v if isinstance(v, str) else type(v).__name__ for k, v in ns.items() if str.__str__(k) in ('f', '__name__')])


class Holder:
    pass


h = Holder()
h.__dict__[Odd('x')] = 'odd'
h.x = 'plain'
print(h.x, len(h.__dict__))
h.x = 'again'
print(h.x, list(h.__dict__.values()))
del h.x
print(list(h.__dict__.values()), hasattr(h, 'x'))
