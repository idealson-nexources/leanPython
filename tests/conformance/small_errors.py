# errors found by running the same lines on both interpreters: their texts, their place, their context
import asyncio
import traceback


def show(src, **names):
    try:
        exec(compile(src, "<src>", "exec"), names)
        print(src.splitlines()[-1], "->", names.get("r"))
    except Exception as e:
        tb = [(f.lineno, f.colno, f.end_colno) for f in traceback.extract_tb(e.__traceback__)[1:]]
        print(src.splitlines()[-1], "->", type(e).__name__, e, tb, repr(e.__context__))


# a float divided by zero
for a in "1", "1.0", "True", "10**30":
    for b in "0", "0.0", "-0.0", "False":
        for op in "%", "//", "/":
            show(f"a = {a}; b = {b}; r = a {op} b")
        show(f"r = divmod({a}, {b})")
show("r = (1.0).__rmod__(0.0)")
show("r = (0.0).__rdivmod__(2)")

# a separator of thousands is not for texts
for s in ",", "_", "5,", ",s", "_s", "s,", ",.3", "<5,", "^_", "z", "#", "0", "05", "=5", "+", " ":
    show(f"r = format('ab', {s!r})")
    show(f"r = '{{:{s}}}'.format('ab')")
for x in "1", "1.5", "True", "1j", "None":
    show(f"r = format({x}, ',')")

# a class pattern: the place is the whole pattern
C = "class C:\n  __match_args__ = %s\n  x = 1\n  @property\n  def p(self): raise ValueError('p')\nmatch C():\n  case C(%s): r = 1"
show(C % ("('x', 'x')", "a, b"))
show(C % ("['x']", "a"))
show(C % ("(1,)", "a"))
show(C % ("('x',)", "a, b"))
show(C % ("('x',)", "a, x=b"))
show(C % ("()", "p=b"))
show(C % ("('x',)", "2"))
show("match 1:\n  case int(a, b): r = a")
show("X = 5\nmatch 1:\n  case X(): r = 1")
show("match 1:\n  case str() | Y(): r = 1")

# the other patterns, whose tests call functions of the value
V = '''class V:
  A = 5
  def __eq__(self, x): raise ValueError('eq')
  def __len__(self): %s
  def __getitem__(self, i): raise ValueError('item')
  def keys(self): raise ValueError('keys')
  def get(self, *a): raise ValueError('get')
import collections.abc as abc
abc.%s.register(V)
match V():
  case []: r = 0
  case %s:
    r = 1'''
for kind, size in ("Sequence", "raise ValueError('len')"), ("Sequence", "return 2"), ("Mapping", "raise ValueError('len')"), ("Mapping", "return 2"):
    for p in "5", "-5", "1+2j", "'a' 'b'", "None", "True", "V.A", "1 | 2", "[1, 2]", "[a, *b]", "a, b", "[*_]", "{'a': 1}", "{'a': _, **r}", "{**r}", "[_, _]":
        show(V % (size, kind, p))

# others
show("r = bytearray(b'a').extend('ab')")
show("r = bytearray(b'a').extend('')")
show("r = range(5)['a']")
show("r = range(5).index('a')")
show("r = range(5).index(9)")
show("r = range(5).index(True)")
show("r = range(5).index(2.0)")
show("r = range(5).index(2.5)")

# `except*` with an exception that is in no group: the group holds a tuple
show("try: raise ValueError(1)\nexcept* ValueError as e: r = e, e.args")
show("try: raise KeyboardInterrupt(1)\nexcept* KeyboardInterrupt as e: r = e, e.args")
show("try:\n  raise ExceptionGroup('g', [ValueError(1), TypeError(2)])\nexcept* ValueError as e: r = e, e.args\nexcept* TypeError as e: r += e, e.args")

# `mro` of a metaclass may give any iterable
M = "class M(type):\n  def mro(c): return %s\nclass A(metaclass=M): pass\nr = [k.__name__ for k in A.__mro__]"
for x in "(c, object)", "iter([c, object])", "(k for k in (c, object))", "{c: 1, object: 2}", "5", "None", "[c, 5]", "'ab'", "[]", "type.mro(c)":
    show(M % x)


# raised by a function written in C inside of a task, while an exception is handled outside
async def ignores():
    try:
        yield 1
    except GeneratorExit:
        yield 2


def chain(e):
    out = []
    while e is not None:
        out.append(repr(e))
        e = e.__context__
    return out


async def begin(a):
    await anext(a)
    try:
        await a.aclose()
    except RuntimeError as e:
        print(chain(e))


async def stop(a):
    print([chain(x) for x in await asyncio.gather(a.aclose(), return_exceptions=True)])


loop = asyncio.new_event_loop()
a = ignores()
loop.run_until_complete(begin(a))
try:
    raise KeyError("outside")
except KeyError:
    loop.run_until_complete(stop(a))
a = ignores()
loop.run_until_complete(begin(a))
loop.run_until_complete(stop(a))
loop.close()
