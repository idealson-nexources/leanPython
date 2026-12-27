# Generators that yield again when they are closed or dropped: what their stack and their exceptions keep until the next collection, and what does not wait for it;
# the frames that called them; `finally` of those that wait in a handler.
import gc, sys
gc.disable()
sys.unraisablehook = lambda u: print("unraisable", repr(u.exc_value), u.exc_value.__traceback__ and u.exc_value.__traceback__.tb_frame.f_code.co_name, end=" ")
class V:
    def __init__(s, n): s.n = n
    def __del__(s): print("del", s.n, end=" ")
def a():
    v = V("a")
    try: yield 1
    except GeneratorExit: yield 2
def b():
    v = V("b")
    try: yield 1
    except GeneratorExit: pass
    yield 2
def c():
    v = V("c")
    try: yield 1
    finally: yield 2
def d():
    v = V("d")
    try: yield 1
    finally:
        for q in [V("it")]: yield 2
def e():
    v = V("e")
    try: yield 1
    except GeneratorExit as x:
        x.__traceback__ = None; yield 2
def f():
    v = V("f")
    try: 1/0
    except ZeroDivisionError:
        for q in 1, 2, 3:
            try: yield 1
            except GeneratorExit: pass
def g():
    v = V("g")
    try: yield 1
    except GeneratorExit:
        v = V("g2")
        try: 1/0
        except ZeroDivisionError: yield 2
def i():
    v = V("i")
    try: yield 1
    except GeneratorExit: yield from [V("i2")]
for k in a, b, c, d, e, f, g, i:
    x = k(); next(x); del x; print("| gc", end=" "); gc.collect(); print("|", k.__name__)
def g1():
    v = V("g1")
    try: yield 1
    except Exception as e: x = yield 8
    finally:
        try:
            for q in range(2): x = yield 26
            yield 28
        finally: print("f20", end=" ")
def g2():
    v = V("g2")
    try: yield 1
    except Exception as e: x = yield 8
    finally:
        x = yield 26
        yield 28
def g3():
    v = V("g3")
    try: yield 1
    except Exception as e:
        try: yield 8
        finally: yield 9
def g4():
    v = V("g4")
    try: yield 1
    except Exception as e:
        try: yield 8
        except StopIteration as x: yield 9
def d(f, *a):
    for n in range(3):
        g = f(); next(g)
        for x in a:
            try: g.throw(x)
            except BaseException as e: print(repr(e), end=" ")
        try:
            for _ in range(n): print(next(g, 0), end=" ")
        except Exception as e: print(repr(e), end=" ")
        del g; print("gone", end=" "); gc.collect(); print()
for f in g1, g2, g3, g4: d(f, ExceptionGroup('g', [KeyError(1), ValueError(2)]), StopIteration(2)); d(f, KeyError(1), KeyError(2)); d(f, KeyError(1));  x = KeyError(); d(f, x, x)
gc.collect(); print()
def g0():
    v = V("g0")
    try: del v; del v
    except* Exception as e: x = yield 8
def g1():
    v = V("g1")
    next(other, 0); print("-", end=" ")
def h0():
    v = V("h0")
    try: del v; del v
    except Exception as e: x = yield 8
def f1():
    v = V("f1"); next(other, 0)
for z in g0, h0:
    for do in lambda g: next(g, 0), lambda g: g.throw(KeyError), list:
        other = z(); g = g1()
        try: do(g)
        except Exception as e: print(repr(e), end=" ")
        print("|", end=" "); del g, other
    print()
    other = z(); f1(); print("|"); del other
def a():
    try: raise KeyError
    except KeyError as e: yield 1
    finally:
        yield 2
        print("end a", end=" ")
def a2():
    try: raise KeyError
    except KeyError: yield 1
    finally:
        try: yield 2
        finally: print("end a2", end=" ")
def a3():
    try: yield 1
    finally:
        try: yield 2
        finally: print("end a3", end=" ")
def a4():
    try: raise KeyError
    except KeyError as e: yield 1
    finally:
        try: yield 2
        finally: print("end a4", end=" ")
def a5():
    try: yield 1
    except ValueError: yield 3
    finally:
        try: yield 2
        finally: print("end a5", end=" ")
def b():
    def g0(): yield from h()
    def h():
        try: yield "a"
        finally: print("end h", end=" ")
    for q in g0():
        try: raise KeyError
        except* KeyError as e: yield 1
def b2():
    def h():
        try: yield "a"
        finally: print("end h", end=" ")
    for q in h():
        try: raise KeyError
        except KeyError as e: yield 1
def b3():
    def h():
        try: yield "a"
        finally: print("end h", end=" ")
    try: raise ValueError
    finally:
        for q in h():
            try: raise KeyError
            except* KeyError as e: yield 1
for f in a, a2, a3, a4, a5, b, b2, b3:
    for ex in ValueError, StopIteration, None:
        for n in 0, 1:
            x = f(); next(x)
            if ex:
                try: x.throw(ex(1))
                except Exception as e: print(type(e).__name__, end=" ")
            try:
                for _ in range(n): next(x, 0)
            except Exception as e: print(type(e).__name__, end=' ')
            del x; print("| dropped", end=" "); gc.collect(); print("|", f.__name__, ex, n)
gc.collect(); print()
def gen1():
    try: yield "a"
    finally: print("closed")
def g0(): yield from gen1()
def g1():
    try: raise KeyError
    finally:
        for q in g0():
            try: raise RuntimeError
            except* Exception as e: yield 19
def g2():
    for q in g0():
        try: raise RuntimeError
        except Exception as e: yield 19
def g3():
    for q in gen1():
        try: raise RuntimeError
        except* Exception as e: yield 19
def g4():
    for q in gen1():
        try: raise RuntimeError
        except* Exception: yield 19
def g5():
    try: raise KeyError
    finally:
        for q in gen1(): yield 19
for f in g1, g2, g3, g4, g5:
    x = f(); next(x); del x; print(f.__name__, "gone"); gc.collect(); print("|")
def g1():
    try: yield 1
    finally:
        try: raise RuntimeError
        except* Exception as e: yield 19
        print("left")
def g2():
    try: yield 1
    except Exception as e: yield 8
    finally:
        try: yield 26
        finally: print("f20")
def run(f, *a):
    for x in a: print(x())
    f[0] = None; print("gone")
def d():
    g = g1(); s = [g]
    for h in (lambda: g.gi_running), (lambda: next(g)), (lambda: next(g)), (lambda: next(g)):
        try: h()
        except Exception as e: print(repr(e))
    s[0] = None; print("gone")
d(); print("d")
def d():
    g = g2(); s = [g]
    for h in (lambda: next(g)), (lambda: g.throw(KeyError)), (lambda: g.throw(StopIteration(2))):
        try: h()
        except Exception as e: print(repr(e))
    s[0] = None; print("gone")
d(); print("d")
