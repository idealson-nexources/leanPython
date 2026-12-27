# Classes drawn at random: descriptors, metaclasses, `__set_name__`, `__init_subclass__`, `__slots__` and multiple inheritance; what they do is compared.
# With FIRST LAST: those programs, `-s N`: the text of one.
import random, sys, re
NAMES = "abcd"
class Gen:
    def __init__(s, seed): s.r = random.Random(seed); s.out = []; s.metas = []; s.descs = []; s.classes = []; s.n = 0
    def ch(s, *a): return s.r.choice(a)
    def p(s, x): return s.r.random() < x
    def w(s, t): s.out.append(t)
    def desc(s):
        n = "D%d" % len(s.descs); b = s.ch("", "", "(property)", "(classmethod)", "(staticmethod)") if s.p(.25) else ("(%s)" % s.r.choice(s.descs) if s.descs and s.p(.2) else "")
        s.w("class %s%s:" % (n, b)); k = 0
        special = b and not b.startswith("(D")
        s.w("    def __init__(s, *a):\n        s.tag = %r%s" % (n, "\n        super().__init__(*(a or (lambda *a: ('f', len(a)),)))" if special else ""))
        if s.p(.5):
            s.w("    def __set_name__(s, o, n): log('set_name', s.tag, o, n)%s" % s.ch("", "", "", "; o.z = n", "; 1/0", "; setattr(o, n, 7)", "; setattr(o, n + '_', s)"))
        if s.p(.75): s.w("    def __get__(s, o, t=None): log('get', s.tag, o, t); return %s" % (s.ch("super().__get__(o, t)", "5") if b else s.ch("5", "s", "(o is None, 1)", "o.b", "getattr(t, 'c', 0)", "raise_(AttributeError('dg'))", "raise_(KeyError('dg'))")))
        if s.p(.45): s.w("    def __set__(s, o, v): log('set', s.tag, o, v)%s" % s.ch("", "; o.__dict__['a'] = v", "; raise AttributeError('ds')", "; object.__setattr__(o, 'q', v)"))
        if s.p(.35): s.w("    def __delete__(s, o): log('delete', s.tag, o)%s" % s.ch("", "; raise AttributeError('dd')", "; o.__dict__.clear()"))
        s.descs.append(n)
    def meta(s):
        n = "M%d" % len(s.metas); b = s.r.choice(s.metas) if s.metas and s.p(.5) else "type"
        if len(s.metas) > 1 and s.p(.2): b = ", ".join(s.r.sample(s.metas, 2))
        s.w("class %s(%s):" % (n, b))
        s.w("    x%s = 0" % n)
        if s.p(.3): s.w("    @classmethod\n    def __prepare__(m, name, bases, **k): log('prepare', name, len(bases), sorted(k)); return %s" % s.ch("{}", "{'pre': 1}", "NS()", "NS(a=3)", "super().__prepare__(name, bases, **k)"))
        if s.p(.4): s.w("    def __new__(m, name, bases, ns, **k):\n        log('mnew', m, name, sorted(k))\n        c = super().__new__(m, name, bases, %s%s)\n        log('made', c); return c" % (s.ch("ns", "dict(ns)", "{**ns, 'madeby': m}"), s.ch(", **k", ", **k", "")))
        if s.p(.4): s.w("    def __init__(c, name, bases, ns, **k): log('minit', c, name, sorted(k)); super().__init__(name, bases, ns%s)" % s.ch("", "", ", **k"))
        if s.p(.3): s.w("    def __call__(c, *a, **k): log('mcall', c, len(a)); return %s" % s.ch("super().__call__(*a, **k)", "super().__call__(*a, **k)", "c.__new__(c)", "3"))
        if s.p(.2): s.w("    def mro(c): log('mro', c.__name__); return %s" % s.ch("super().mro()", "super().mro()", "[c, *super().mro()[1:]]", "(*super().mro(),)", "3"))
        if s.p(.2): s.w("    def __getattr__(c, n):\n        if n[0] == '_': raise AttributeError(n)\n        log('mgetattr', c, n); %s" % s.ch("return 9", "raise AttributeError(n)"))
        if s.p(.15): s.w("    def __getattribute__(c, n):\n        if n[0] != '_': log('mgetattribute', n)\n        return super().__getattribute__(n)")
        if s.p(.2): s.w("    def __setattr__(c, n, v): log('msetattr', n); super().__setattr__(n, v)")
        if s.p(.15): s.w("    def __delattr__(c, n): log('mdelattr', n); super().__delattr__(n)")
        if s.p(.15): s.w("    def __instancecheck__(c, o): log('icheck', c, o); return %s" % s.ch("super().__instancecheck__(o)", "1", "[]"))
        if s.p(.15): s.w("    def __subclasscheck__(c, o): log('scheck', c, o); return %s" % s.ch("super().__subclasscheck__(o)", "1", "''"))
        if s.p(.3): s.w("    %s = %s" % (s.r.choice(NAMES), s.value()))
        if s.p(.2): s.w("    def __%s__(c, *a): log('mop'); return %s" % (s.ch("len", "contains", "iter", "getitem", "or", "eq", "bool", "dir", "add"), s.ch("1", "['a']", "NotImplemented")))
        s.metas.append(n)
    def value(s):
        k = s.r.randrange(13)
        if k < 5 and s.descs: return "%s()" % s.r.choice(s.descs)
        if k == 5: return "property(lambda s: ('prop', s))"
        if k == 6: return "property(lambda s: ('prop', s), lambda s, v: log('pset', v), lambda s: log('pdel'))"
        if k == 7: return "classmethod(lambda c, *a: ('cm', c, a))"
        if k == 8: return "staticmethod(lambda *a: ('sm', a))"
        if k == 9: return "lambda s, *a: ('fn', s, a)"
        if k == 10: return "functools.cached_property(lambda s: log('cached') or 4)"
        if k == 11: return "functools.partialmethod(lambda s, *a: ('pm', s, a), 1)"
        return str(s.r.randrange(10))
    def slots(s):
        k = s.r.randrange(9); xs = s.r.sample(NAMES + "ef", s.r.randrange(4))
        if k == 0: return "()"
        if k == 1: return repr(s.ch("a", "b", "__dict__", "__weakref__", "e"))
        if k == 2: return repr(tuple(xs + ["__dict__"]))
        if k == 3: return repr(xs + ["__weakref__"])
        if k == 4: return repr({x: "doc " + x for x in xs})
        if k == 5: return repr(tuple(xs + s.ch(["__a"], ["__e_"], ["1x"], [3], ["__dict__", "__dict__"], ["__class__"], ["__module__"], ["__qualname__"])))
        return repr(tuple(xs))
    def cls(s):
        n = "C%d" % len(s.classes); k = s.ch(0, 1, 1, 1, 2, 2, 3); bs = s.r.sample(s.classes, min(k, len(s.classes)))
        if s.p(.18): bs.insert(s.r.randrange(len(bs) + 1), s.ch("int", "list", "dict", "str", "tuple", "Exception", "object", "type", "bool", "property", "typing.Generic[T]", "set", "float", "OSError"))
        kw = []
        if s.metas and s.p(.45): kw.append("metaclass=%s" % s.r.choice(s.metas))
        if s.p(.25): kw.append(s.ch("k=1", "j=2", "k=1, j=2"))
        a = ", ".join(bs + kw)
        s.w("try:\n    class %s%s:\n        'doc'" % (n, "(%s)" % a if a else ""))
        def w(t): s.w("\n".join("        " + l for l in t.split("\n")))
        if s.p(.4): w("__slots__ = %s" % s.slots())
        for x in NAMES:
            if s.p(.3): w("%s = %s" % (x, s.value()))
        if s.p(.3): w("def __init_subclass__(c, %s): log('init_subclass', %r, c, sorted(locals())); %s" % (s.ch("**k", "k=0, **kw", "/, j=0, **k"), n, s.ch("super().__init_subclass__()", "super().__init_subclass__()", "pass", "c.a = 1", "raise ValueError('is')", "super().__init_subclass__(z=1)")))
        if s.p(.25): w("def __init__(s, *a): log('init', %r, len(a)); %s" % (n, s.ch("super().__init__()", "super().__init__(*a)", "s.a = 1", "s.b = 2; s.c = 3", "return 1", "pass")))
        if s.p(.2): w("def __new__(c, *a): log('new', %r, c); return %s" % (n, s.ch("super().__new__(c)", "super().__new__(c, *a)", "object.__new__(c)", "object.__new__(%s)" % (s.classes[0] if s.classes else "c"), "None")))
        if s.p(.15): w("def __getattr__(s, n):\n    if n[:2] == '__': raise AttributeError(n)\n    log('getattr', %r, n); %s" % (n, s.ch("return 8", "raise AttributeError(n)", "raise KeyError(n)", "return super().__getattribute__(n)")))
        if s.p(.12): w("def __getattribute__(s, n):\n    if n[:2] != '__': log('getattribute', %r, n)\n    return %s" % (n, s.ch("super().__getattribute__(n)", "object.__getattribute__(s, n)", "super().__getattribute__(n) if n != 'a' else raise_(AttributeError('ga'))")))
        if s.p(.12): w("def __setattr__(s, n, v): log('setattr', %r, n); super().__setattr__(n, v)" % n)
        if s.p(.1): w("def __delattr__(s, n): log('delattr', %r, n); super().__delattr__(n)" % n)
        if s.p(.1): w("def __class_getitem__(c, i): return ('cgi', c, i)")
        if s.p(.25): w("def m(s, *a): return (%r, super().%s)" % (n, s.ch("m()", "a", "b", "__init__.__name__", "__thisclass__")))
        if s.p(.12): w("def __%s__(s, *a): return %s" % (s.ch("eq", "add", "radd", "len", "bool", "call", "getitem", "iter", "enter", "hash", "contains", "lt", "str", "format", "getstate", "dir"), s.ch("NotImplemented", "1", "'x'", "[]", "s")))
        if s.p(.06): w("__%s__ = None" % s.ch("eq", "hash", "len", "iter", "add", "getitem", "contains", "call", "init_subclass", "set_name", "class", "getattr"))
        if s.p(.06): w("__class__ = %s" % s.ch("int", "property(lambda s: int)"))
        s.w("except Exception as e: err(e); %s = %s" % (n, s.r.choice(s.classes) if s.classes else "object")); s.w("else: showc(%s)" % n)
        s.classes.append(n)
    def op(s):
        c = s.r.choice(s.classes); x = s.r.choice(NAMES + "ezm"); k = s.r.randrange(30); o = s.ch("o", "o", "o", c)
        c2 = s.r.choice(s.classes)
        return (["%s.%s" % (o, x)] * 6 + ["setattr(%s, %r, %s)" % (o, x, s.ch("1", "2", s.value()))] * 4 + ["delattr(%s, %r)" % (o, x)] * 3 + ["%s.%s(%s)" % (o, x, s.ch("", "1"))] * 2 + ["attrs(o)", "o.m()", "names(o)",
            "setattr(%s, '__bases__', (%s,))" % (c, ", ".join(s.r.sample(s.classes + ["object"], s.ch(1, 1, 2, 2) if len(s.classes) > 1 else 1))), "setattr(o, '__class__', %s)" % c2, "isinstance(o, %s), issubclass(%s, %s)" % (c, c2, c),
            "super(%s, o).%s" % (c, x), "super(%s, %s).%s" % (c, c2, x), "copy.copy(o)", "o.__reduce_ex__(2)", s.ch("len(o)", "o + 1", "1 + o", "o == 1", "hash(o) and 0", "bool(o)", "o[0]", "list(o)", "1 in o", "o()", "o < 1", "str(o)", "format(o)", "o == o", "%s[0]" % c, "len(%s)" % c, "%s | 1" % c, "1 in %s" % c),
            "type(%r, (%s,), {%r: %s})" % ("T", ", ".join(s.r.sample(s.classes, min(len(s.classes), s.ch(1, 2)))), x, s.value()), "inspect.getattr_static(o, %r)" % x, "%s is object or [k.__name__ for k in %s.__subclasses__()]" % (c, c), "weakref.ref(o) and 1", "setattr(o, '__dict__', {%r: 1})" % x])[k]
    def make(s):
        for _ in range(s.r.randrange(1, 4)): s.desc()
        for _ in range(s.r.randrange(0, 4)):
            s.w("try:"); i = len(s.out); s.meta(); s.out[i:] = ["\n".join("    " + l for l in t.split("\n")) for t in s.out[i:]]; s.w("except Exception as e: err(e); %s = type" % s.metas[-1])
        for _ in range(s.r.randrange(2, 6)): s.cls()
        for c in s.classes[::-1][:3]:
            s.w("o = new(%s)" % c)
            for _ in range(s.r.randrange(3, 9)): t = s.op(); s.w("do(%r, lambda: (%s))" % (t, t))
        return "\n".join(s.out) + "\n"
import functools, copy, inspect, typing, weakref
T = typing.TypeVar("T")
class NS(dict): pass
def raise_(e): raise e
class Run:
    def __init__(s): s.lines = []; s.busy = 0
    def show(s, v, d=0):
        t = type(v)
        if t is str and " at 0x" in v: return re.sub("0x[0-9a-f]+", "0x", repr(v))
        if t in (int, str, bool, float, type(None), type(NotImplemented)): return repr(v)
        if t in (tuple, list) and d < 3: return "(%s)" % ", ".join(s.show(x, d + 1) for x in v)
        if t is dict and d < 3: return "{%s}" % ", ".join("%s: %s" % (s.show(a, d + 1), s.show(b, d + 1)) for a, b in v.items())
        if isinstance_(v, type): return "<%s>" % type.__dict__["__name__"].__get__(v)
        return "<<%s>>" % type.__dict__["__name__"].__get__(t)
    def log(s, *a):
        if len(s.lines) > 400: raise RecursionError("log")
        s.lines.append("  " + " ".join(s.show(x) for x in a))
    def err(s, e):
        t = "%s: %s" % (type.__dict__["__name__"].__get__(type(e)), e if type(e) in (AttributeError, TypeError, KeyError, ValueError, ZeroDivisionError, RuntimeError) else "?")
        t = re.sub(r"0x[0-9a-f]+", "0x", t)
        s.lines.append("! " + t + "".join("\n!  " + n for n in getattr(e, "__notes__", ())) + (" / " + type(e.__cause__).__name__ if e.__cause__ is not None else "") + (" // " + type(e.__context__).__name__ if e.__context__ is not None else ""))
    def do(s, t, f):
        try: v = f()
        except Exception as e: s.lines.append("> " + t); s.err(e)
        else: s.lines.append("> %s = %s" % (t, s.show(v)))
    def new(s, c):
        try: o = c()
        except Exception as e: s.err(e); return 0
        s.lines.append(re.sub("0x[0-9a-f]+", "0x", "new " + s.show(o))); return o
    def showc(s, c):
        g = lambda n: type.__dict__[n].__get__(c)
        d = type.__dict__["__dict__"].__get__(c)
        s.lines.append("class %s %s mro %s base %s own %s %s" % (s.show(c), s.show(type(c)), s.show(list(g("__mro__"))), s.show(g("__base__")), list(d), (g("__basicsize__") - g("__base__").__basicsize__, g("__dictoffset__") != 0, g("__weakrefoffset__") != 0, bool(g("__flags__") >> 20 & 1))))
    def attrs(s, o):
        try: return dict(object.__getattribute__(o, "__dict__"))
        except AttributeError: return "no dict"
    def names(s, o): return [n for n in dir(o) if n[:2] != "__"]
isinstance_ = lambda v, t: t in type.__dict__["__mro__"].__get__(type(v))
def one(seed):
    r = Run(); src = Gen(seed).make()
    g = dict(log=r.log, err=r.err, do=r.do, new=r.new, showc=r.showc, attrs=r.attrs, names=r.names, raise_=raise_, NS=NS, T=T, functools=functools, copy=copy, inspect=inspect, typing=typing, weakref=weakref, __name__="p")
    try: exec(compile(src, "p%d" % seed, "exec"), g)
    except Exception as e: r.lines.append("END"); r.err(e)
    return r.lines
if __name__ == "__main__":
    if len(sys.argv) < 2: sys.argv += ["2027", "2127"]
    if sys.argv[1] == "-s": print(Gen(int(sys.argv[2])).make())
    else:
        for n in range(int(sys.argv[1]), int(sys.argv[2])): print("#", n); print(re.sub("0x[0-9a-f]+", "0x", "\n".join(one(n))), flush=True)
