# Generators drawn at random, closed, dropped or resumed while exceptions are on their way.
# With FIRST LAST: those programs, `-s N`: the text of one.
import random, sys, re
class Gen:
    def __init__(s, seed): s.r = random.Random(seed); s.n = 0
    def ch(s, *a): return s.r.choice(a)
    def p(s, x): return s.r.random() < x
    def exc(s): return s.ch("KeyError(%d)" % s.r.randrange(9), "ValueError", "StopIteration(%d)" % s.r.randrange(9), "GeneratorExit()", "RuntimeError('r')", "ZeroDivisionError", "Own(3)", "ExceptionGroup('g', [KeyError(1), ValueError(2)])", "StopAsyncIteration()", "KeyboardInterrupt")
    def block(s, d, ind, g):
        out = []
        for _ in range(s.ch(1, 1, 2, 2, 3)): out += s.stmt(d, ind, g)
        return out
    def names(s): return s.ch("KeyError", "ValueError", "(KeyError, ZeroDivisionError)", "GeneratorExit", "Exception", "BaseException", "StopIteration", "RuntimeError", "Own", "3 if n > 40 else Exception")
    def stmt(s, d, ind, g):
        s.n += 1; k = s.r.randrange(24 if d else 12); i = "    " * ind; n = s.n
        if k < 3: return [i + "x = yield %d" % n, i + "log('got', x)"]
        if k == 3: return [i + "log(%d, exc())" % n]
        if k == 4: return [i + "log('yf', (yield from %s))" % s.ch("g0(1)" if g else "[7, 8]", "iter([1, 2])", "Sub(%d)" % n, "Bare(%d)" % n, "gen1()", "(q for q in (1, 2))")]
        if k == 5: return [i + "raise " + s.exc()]
        if k == 6: return [i + "raise %s from %s" % (s.exc(), s.ch("None", "KeyError('cause')", "sys.exception()"))]
        if k == 7: return [i + s.ch("raise", "return %d" % n, "return", "return (yield)", "1/0", "v = Val(%d)" % n, "del v")]
        if k == 8: return [i + "me.append(1); log(tryit(lambda: %s))" % s.ch("next(self[0])", "self[0].close()", "self[0].throw(KeyError)", "self[0].send(None)", "self[0].gi_running")]
        if k == 9: return [i + "next(other, 0); log(exc())"]
        if k == 10: return [i + "for q in %s:" % s.ch("g0(2)" if g else "range(3)", "range(2)", "Bare(3)")] + s.block(0, ind + 1, g) + [i + "    " + s.ch("break", "continue", "pass", "log(q)")]
        if k == 11: return [i + "log((yield (yield %d)))" % n]
        if k in (12, 13, 14, 15, 16):
            o = [i + "try:"] + s.block(d - 1, ind + 1, g)
            h = s.ch(0, 1, 1, 2); star = s.p(.15) and h
            for _ in range(h):
                o += [i + "except%s %s%s:" % ("*" if star else "", s.ch("KeyError", "ValueError", "Exception") if star else s.names(), s.ch("", " as e")), i + "    log('h%d', exc())" % n] + ([l for l in s.block(d - 1, ind + 1, g) if not re.search(r"\b(return|break|continue)\b", l)] if star else s.block(d - 1, ind + 1, g))
            if h and s.p(.3): o += [i + "else:"] + s.block(d - 1, ind + 1, g)
            if not h or s.p(.4): o += [i + "finally:", i + "    log('f%d', exc())" % n] + s.block(d - 1, ind + 1, g)
            return o
        if k in (17, 18, 19): return [i + "with CM(%d, %d)%s:" % (n, s.r.randrange(4), s.ch("", " as v"))] + s.block(d - 1, ind + 1, g)
        if k == 20: return [i + "while tick():"] + s.block(d - 1, ind + 1, g)
        if k == 21: return [i + "if x:"] + s.block(d - 1, ind + 1, g) + ([i + "else:"] + s.block(d - 1, ind + 1, g) if s.p(.5) else [])
        if k == 22: return [i + "with contextlib.suppress(%s):" % s.ch("KeyError", "Exception", "GeneratorExit")] + s.block(d - 1, ind + 1, g)
        return [i + "for q in g0(3) if %d else ():" % (g > 0)] + s.block(d - 1, ind + 1, g)
    def make(s):
        o = []
        for g in range(2): o += ["def g%d(*a):" % g, "    n = x = 0; v = Val('g%d')" % g] + s.block(3, 1, g) + ["    yield 'end%d'" % g]
        if s.p(.3): o += ["g1 = contextlib.contextmanager(g1)", "def use():", "    with g1() as v:"] + s.block(1, 2, 1) + ["    yield 'used'", "g1 = use"]
        o += ["other = g0()", "def drive():", "    g = g1(); self[0] = g"]
        for _ in range(s.r.randrange(3, 9)):
            c = s.ch("next(g)", "next(g)", "next(g)", "g.send(%d)" % s.r.randrange(3), "g.throw(%s)" % s.exc(), "g.close()", "g.throw(%s)" % s.exc(), "[*g]", "next(g, 'dflt')", "(g.gi_frame is None, g.gi_running, g.gi_suspended, show(g.gi_yieldfrom))")
            if s.p(.3): o += ["    try: raise Own(9)", "    except Own as e: do(%r, lambda: %s)" % (c, c)]
            else: o.append("    do(%r, lambda: %s)" % (c, c))
        o += ["    self[0] = None; %s; log('gone')" % s.ch("del g", "g = None", "pass"), "drive()", "del other; log('last')"]
        return "\n".join(o) + "\n"
class Own(Exception):
    def __init__(s, n): s.n = n
class Run:
    def __init__(s): s.lines = []; s.t = 0; s.cells = [None]
    def show(s, v): return "<%s>" % type(v).__name__ if type(v).__repr__ is object.__repr__ or hasattr(v, "gi_frame") else re.sub("0x[0-9a-f]+", "0x", repr(v))
    def log(s, *a):
        if len(s.lines) > 300: raise SystemExit
        s.lines.append("  " + " ".join(map(str, a)))
    def chain(s, e, d=0):
        if e is None: return "-"
        if d > 6: return "..."
        t = "%s%s" % (type(e).__name__, tuple(e.args) if not isinstance(e, BaseExceptionGroup) else [s.chain(x, 5) for x in e.exceptions])
        tb = []; b = e.__traceback__
        while b: tb.append("%s:%d" % (b.tb_frame.f_code.co_name, b.tb_lineno) if b.tb_frame.f_code.co_filename == "p" else "."); b = b.tb_next
        return "%s@%s%s%s" % (t, ",".join(tb), " from " + s.chain(e.__cause__, d + 1) if e.__cause__ or e.__suppress_context__ else "", " ctx " + s.chain(e.__context__, d + 1) if e.__context__ else "")
    def exc(s): return s.chain(sys.exception())
    def tryit(s, f):
        try: return s.show(f())
        except (Exception, GeneratorExit) as e: return s.chain(e)
    def do(s, t, f):
        try: v = f()
        except (Exception, GeneratorExit, KeyboardInterrupt) as e: s.lines.append("> %s ! %s" % (t, s.chain(e)))
        else: s.lines.append("> %s = %s" % (t, s.show(v)))
    def tick(s): s.t += 1; return s.t % 4
def one(seed):
    import contextlib
    r = Run(); src = Gen(seed).make(); log = r.log
    class CM:
        def __init__(s, n, k): s.n, s.k = n, k
        def __enter__(s): log("enter", s.n); return s
        def __exit__(s, t, v, tb):
            log("exit", s.n, r.chain(v))
            if s.k == 1: return True
            if s.k == 2 and v: raise ValueError("cm")
    class Val:
        def __init__(s, n): s.n = n
        def __del__(s): log("del", s.n)
    class Bare:
        def __init__(s, n): s.n = n % 3 + 1
        def __iter__(s): return s
        def __next__(s):
            s.n -= 1
            if s.n < 0: raise StopIteration("bare")
            return s.n
    class Sub(Bare):
        def send(s, v): log("sub.send", v); return next(s)
        def throw(s, *a): log("sub.throw", len(a)); return s.ch if s.n > 1 else r.lines[0]
        def close(s): log("sub.close")
    def gen1():
        try: yield "a"; yield "b"
        finally: log("gen1", r.exc())
        return "ret"
    sys.unraisablehook = lambda u: r.lines.append("  unraisable " + r.chain(u.exc_value) + " " + str(u.err_msg))
    g = dict(log=log, exc=r.exc, tryit=r.tryit, do=r.do, tick=r.tick, show=r.show, self=r.cells, me=[], CM=CM, Val=Val, Bare=Bare, Sub=Sub, gen1=gen1, Own=Own, sys=sys, contextlib=contextlib, __name__="p")
    try: code = compile(src, "p", "exec")
    except SyntaxError as e: return ["syntax " + str(e)]
    try: exec(code, g)
    except BaseException as e: r.lines.append("END " + r.chain(e)); e = None
    g.clear(); return r.lines
if __name__ == "__main__":
    import warnings, gc; warnings.simplefilter("ignore"); gc.disable()
    if len(sys.argv) < 2: sys.argv += ["4392", "4492"]
    if sys.argv[1] == "-s": print(Gen(int(sys.argv[2])).make())
    else:
        for n in range(int(sys.argv[1]), int(sys.argv[2])): print("#", n); print("\n".join(one(n)), flush=True)
