# Generators dropped or closed while they handle an exception, delegate or ignore `GeneratorExit`; what `throw` and `StopIteration` get as context; when what
# they held is finalized.
import sys, gc
gc.disable()
def unraisable(u):
    e = u.exc_value; tb = e.__traceback__
    print("unraisable", repr(e), repr(e.__context__), tb and tb.tb_frame.f_code.co_name, end=" ")
sys.unraisablehook = unraisable
class V:
    def __init__(s, n): s.n = n
    def __del__(s): print("del", s.n, end=" ")
def bad(n):
    v = V(n)
    try: yield 1
    except GeneratorExit: yield 2
def show(f):
    print(f.__name__, end=": ")
    try: f()
    except BaseException as e: print("raised", repr(e), end=" ")
    print("|")
class Sub:
    n = 0
    def __iter__(s): return s
    def __next__(s): s.n += 1; return s.n
    def close(s): print("closed", end=" ")
def d():
    def g(): yield from Sub()
    x = g(); next(x); del x
def d2():
    def g(): yield from Sub()
    x = g(); next(x); x.close()
def d3():
    class S(Sub):
        def close(s): raise KeyError("in close")
    def g(): yield from S()
    x = g(); next(x); x.close()
def star():
    try: raise ExceptionGroup("g", [KeyError(1), ValueError(2)])
    except* ValueError: raise KeyboardInterrupt
def star2():
    def g():
        try:
            try: raise ExceptionGroup("g", [KeyError(1)])
            except* KeyError: yield 1
        finally: print("finally", end=" ")
    x = g(); next(x); del x
def star3():
    def g():
        try: raise ExceptionGroup("g", [KeyError(1)])
        except* KeyError as e: yield 1
        finally: print("finally", end=" ")
    x = g(); next(x); del x
def star4():
    def g():
        try: raise ExceptionGroup("g", [KeyError(1), ValueError(2)])
        except* KeyError as e:
            try: yield 1
            finally: print("finally", end=" ")
        except* ValueError: print("second", end=" ")
    x = g(); next(x); del x; print("dropped", end=" ")
    x = g(); next(x); next(x, 0)
def star5():
    def g():
        try:
            try: raise KeyError(1)
            finally: yield 2
        finally: print("finally", end=" ")
    x = g(); next(x); del x
def star6():
    def g():
        try: raise KeyError(1)
        except KeyError:
            raise ValueError
        finally:
            yield 2; print("never")
    x = g(); next(x); del x
def leave_loop():
    for q in bad("a"): break
def error_in_loop():
    def g():
        w = V("w")
        for q in bad("b"): raise KeyError
        yield
    next(g())
def return_in_loop():
    def g():
        w = V("w")
        for q in bad("c"): return
        yield
    next(g(), 0)
def close_in_loop():
    def g():
        w = V("w")
        for q in bad("e"): yield 1
    x = g(); next(x); x.close(); print("closed", end=" ")
def loop_in_group():
    def g():
        try: raise KeyError(1)
        except* KeyError:
            for q in bad("f"): yield 1
    x = g(); next(x)
    try: x.throw(ValueError)
    except BaseException as e: print(repr(e), repr(e.exceptions[0].__context__), end=" ")
def ctx(e):
    r = []
    while e is not None: r.append(repr(e)); e = e.__context__
    return r
def contexts():
    def one(v):
        return v; yield
    for do in (lambda x: x.throw(ValueError(1)), next, lambda x: x.send(None), lambda x: x.throw(KeyError)):
        for v in None, 3:
            for ended in 0, 1:
                x = one(v)
                if ended: list(x)
                try: raise RuntimeError
                except RuntimeError:
                    try: do(x)
                    except Exception as e: print(ctx(e), end=" ")
def close_context():
    def g():
        try: yield 1
        finally: print(ctx(sys.exception()), end=" ")
    x = g(); next(x)
    try: raise KeyError
    except KeyError: x.close()
    x = bad("i"); next(x)
    try: raise KeyError
    except KeyError:
        try: x.close()
        except RuntimeError as e: print(ctx(e), end=" ")
def frames():
    def g(how):
        try: yield 1
        finally:
            kept.append(sys.exception())
            if how: raise KeyError
    def h(): 1/0; yield
    kept = []
    def back(tb=None): f = (tb or kept[-1].__traceback__).tb_frame; print(f.f_code.co_name, f.f_back and f.f_back.f_code.co_name, end=" ")
    x = g(0); next(x); x.close(); back()
    x = g(0); next(x); del x; back()
    x = g(1); next(x)
    try: x.close()
    except KeyError as e: back(e.__traceback__.tb_next)
    for f in next, list:
        try: f(h())
        except ZeroDivisionError as e: back(e.__traceback__.tb_next)
def in_order():
    def g0():
        v = V("g0"); raise StopIteration(1); yield
    def g1():
        v = V("g1"); yield from g0()
    def g2():
        v = V("g2"); next(g0()); yield
    for f in g1, g2:
        for do in next, list, lambda x: x.send(None):
            try: do(f())
            except RuntimeError as e: pass
def held_context():
    def g():
        try: raise KeyError(V("k"))
        except KeyError as e: yield 1
        print("left", end=" "); yield 2
    x = g(); next(x); next(x); print("next", end=" ")
    x = g(); next(x); del x; print("dropped", end=" ")
for f in d, d2, d3, star, star2, star3, star4, star5, star6, leave_loop, error_in_loop, return_in_loop, close_in_loop, loop_in_group, contexts, close_context, frames, in_order, held_context: show(f)
