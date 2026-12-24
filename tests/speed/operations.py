"""Single operations in the shapes that large programs give them (classes 40 deep, properties, records, templates), in nanoseconds of processor time, best of 9,
against CPython.

  operations.py BIN [REGEX]           CPYTHON=… names the other interpreter (python3.12); REGEX: only the operations whose name matches

The shapes are those of Odoo, where they were found in the profile. On a loaded machine the ratios move by 10 to 20 %.
"""
import json, os, re, subprocess, sys, time


def deep(n, base):
    """a class with n bases below it, one after the other"""
    c = base
    for i in range(n): c = type(base)("M%d" % i, (c,), {"__slots__": (), "f%d" % i: 1, "g": 2} if i % 7 == 0 else {"__slots__": (), "f%d" % i: 1})
    return c


RECORDS = """
class Base:
    __slots__ = ('env', '_ids', '_prefetch_ids')
    kind = 5
    def __init__(self, env, ids, prefetch_ids): self.env = env; self._ids = ids; self._prefetch_ids = prefetch_ids
    def meth(self): return self
    def __bool__(self): return bool(self._ids)
    def __len__(self): return len(self._ids)
    def __iter__(self):
        for i in self._ids: yield self.__class__(self.env, (i,), self._ids)
class Field:
    def __get__(self, record, owner=None):
        if record is None: return self
        env = record.env
        try: return env[self][record._ids[0]]
        except KeyError: return None
f = Field(); Base.name = f
Deep = deep(40, Base); env = {f: {1: 'x'}}; r = Deep(env, (1,), (1,)); q = Base(env, (1,), (1,))
"""
MARKUP = """
class M(str):
    def __new__(cls, o='', encoding=None, errors='strict'):
        if hasattr(o, '__html__'): o = o.__html__()
        if encoding is None: return super().__new__(cls, o)
        return super().__new__(cls, o, encoding, errors)
"""
CHOICE = """
class S:
    __slots__ = ('t',)
    def __new__(cls, *a, **k):
        if cls is S: cls = L
        return object.__new__(cls)
class L(S):
    __slots__ = ()
    def __init__(self, c='', /, *a, f=None, **k): self.t = (c, a, ())
"""
MAPPING = """
from collections.abc import Mapping
class M(Mapping):
    def __getitem__(self, k): return d[k]
    def __len__(self): return 1
    def __iter__(self): return iter(d)
d = {'a': 1}; m = M()
"""
FRAMES = """
import sys
def d(n): return d(n - 1) if n else h()
def h():
    f = sys._getframe()
    while f is not None: f = f.f_back
"""
CASES = {  # name: (setup, statement)
    "record: Deep(env, ids, ids), 40 classes": (RECORDS, "Deep(env, (1,), (1,))"),
    "record: the same, 1 class": (RECORDS, "Base(env, (1,), (1,))"),
    "r.name: Field.__get__, 40 classes": (RECORDS, "r.name"),
    "r.name, 1 class": (RECORDS, "q.name"),
    "r.meth(), 40 classes": (RECORDS, "r.meth()"),
    "r.meth(), 1 class": (RECORDS, "q.meth()"),
    "r.env (slot), 40 classes": (RECORDS, "r.env"),
    "r.kind, 40 classes": (RECORDS, "r.kind"),
    "not r, 40 classes": (RECORDS, "not r"),
    "for x in r, 40 classes": (RECORDS, "for x in r: pass"),
    "class with __new__ and __init__": (CHOICE, "S('a', 1, 2)"),
    "subclass of str with __new__": (MARKUP, "M('abc')"),
    "WeakKeyDictionary[k]": ("import weakref\nclass A: pass\na = A(); d = weakref.WeakKeyDictionary(); d[a] = 1", "d[a]"),
    "Mapping.get": (MAPPING, "m.get('a')"),
    "isinstance({}, Mapping)": ("from collections.abc import Mapping\nx = {}", "isinstance(x, Mapping)"),
    "isinstance('a', Iterable)": ("from collections.abc import Iterable", "isinstance('a', Iterable)"),
    "property(attrgetter)": ("from operator import attrgetter\nclass A: p = property(attrgetter('n'))\nx = A(); x.n = 1", "getattr(x, 'p')"),
    "tuple(map(hash, key))": ("k = ('a', None, 1, ('x', 'y'))", "tuple(map(hash, k))"),
    "f(1, 2, d=3) with *c, **k": ("f = lambda self, a, b=None, *c, d=1, **k: (self, a, b)", "f(1, 2, d=3)"),
    "g(*a, **k)": ("def g(s, a, b=0): return a\ndef f(*a, **k): return g(*a, **k)", "f(1, 2, b=3)"),
    "with contextmanager": ("from contextlib import contextmanager\n@contextmanager\ndef c(): yield 1", "with c(): pass"),
    "yield from, 3 levels": ("def a():\n yield 1\n yield 2\ndef b(): yield from a()\ndef c(): yield from b()", "for x in c(): pass"),
    "generator, 10 values": ("def g():\n for i in range(10): yield i", "for x in g(): pass"),
    "dict(d, k=v)": ("a = {'a': 1, 'b': 2}", "dict(a, c=3)"),
    "sys._getframe, f_back 40 times": (FRAMES, "d(40)"),
    "compile and exec of a function": ("s = 'def f(a, b=None):\\n    for x in a:\\n        if x: yield str(x)\\n        else: yield b\\n'", "exec(compile(s, '<t>', 'exec'), {})"),
    "dis.get_instructions": ("import dis\nc = compile('a.b(c, d=e) if f and g else h[1]', '', 'eval')", "{i.opcode for i in dis.get_instructions(c)}"),
    "tokenize an expression": ("import tokenize, io\ns = 'a.b(c, d=e) if f and g else h[1]'", "list(tokenize.generate_tokens(io.StringIO(s).readline))"),
    "textwrap.dedent": ("import textwrap\ns = '\\n'.join('        line %d of code' % i for i in range(20))", "textwrap.dedent(s)"),
    "re.compile, not in the cache": ("import re\nfrom re import _compiler", "_compiler.compile(r'(?P<a>[a-z_]\\w*)\\s*(?:=|:)\\s*(\"[^\"]*\"|\\d+)', 0)"),
    "replace, % and join": ("a = ['a', 'b', 'c']", "('%s, %s'.replace('%%', '%%%%') % tuple(a[:2]))"),
}


def measure(want):
    out = {}
    for name, (setup, stmt) in CASES.items():
        if not re.search(want, name): continue
        g = {"deep": deep, "__name__": "x"}; exec(setup, g); exec("def _t(n):\n for _ in range(n):\n  " + stmt, g); t = g["_t"]; n = 1
        while True:
            a = time.process_time(); t(n); best = time.process_time() - a
            if best > 0.02: break
            n *= 2 if best > 0.002 else 8
        for _ in range(8): a = time.process_time(); t(n); best = min(best, time.process_time() - a)
        out[name] = best / n * 1e9
    return out


if __name__ == "__main__":
    if sys.argv[1:2] == ["--measure"]: print(json.dumps(measure(sys.argv[2]))); sys.exit()
    if not 2 <= len(sys.argv) <= 3: sys.exit(__doc__)
    from count import ENV, binary
    b = [binary(os.environ.get("CPYTHON", "python3.12")), binary(sys.argv[1])]; want = sys.argv[2] if len(sys.argv) > 2 else ""
    c, l = (json.loads(subprocess.run([x, os.path.abspath(__file__), "--measure", want], env=ENV, stdout=subprocess.PIPE, text=True, check=True).stdout) for x in b)
    print(f"{'nanoseconds':42}{'CPython':>10}{'LeanPython':>12}{'ratio':>8}")
    for k in sorted(c, key=lambda k: -l[k] / c[k]): print(f"{k:42}{c[k]:10.0f}{l[k]:12.0f}{l[k] / c[k]:8.1f}")
