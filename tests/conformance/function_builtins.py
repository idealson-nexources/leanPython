# The built-in names of a function are those that stand under `__builtins__` in its globals when it is MADE (`_PyEval_BuiltinsFromGlobals`); the code of a module, and what was made before, keep theirs.
import types, sys, inspect
real = __builtins__
base = dict(vars(real))
def show(label, f):
    try: print(label, f())
    except BaseException as e: print(label, type(e).__name__, e)
def early(x): return len(x)
mine = dict(base, len=lambda x: 'a')
def later():
    def g(x): return len(x)
    return g
code_class = "class C:\n    n = len([1])\n    s = [len(x) for x in [[1]]]\n    t = {len(x) for x in [[1]]}\n    g = list(len(x) for x in [[1]])\n    def m(self): return len([1])"
def run(what):
    global __builtins__
    show(what + ' early', lambda: early([1]))
    __builtins__ = mine
    show(what + ' early after', lambda: early([1]))
    print(what, 'module', len([1]))
    def f(x): return len(x)
    show(what + ' f', lambda: f([1]))
    print(f.__builtins__ is mine, early.__builtins__ is base, early.__builtins__ is vars(real), later().__builtins__ is mine, later()([1]))
    __builtins__ = real
run('run')
__builtins__ = mine
def f(x): return len(x)
print(f([1]), type(f([1])), f.__builtins__ is __builtins__, len([1]))
print((lambda: len([1]))(), list(len(x) for x in [[1]]), [len(x) for x in [[1]]], {len(x) for x in [[1]]}, {len(x): 1 for x in [[1]]})
class C:
    n = len([1])
    s = [len(x) for x in [[1]]]
    t = {len(x) for x in [[1]]}
    g = list(len(x) for x in [[1]])
    b = sys._getframe().f_builtins is mine
    def m(self): return len([1])
    class D:
        n = len([1])
print(C.n, C.s, C.t, C.g, C.b, C().m(), C.D.n)
def gen():
    yield len([1])
    yield sys._getframe().f_builtins is mine
print(list(gen()))
async def co(): return len([1])
try: co().send(None)
except StopIteration as e: print(e.value)
def param[T: len([1])](x: T): return len([1])
print(param(1), param.__type_params__[0].__bound__)
type Al = len([1])
print(Al.__value__)
def deco(k): return k
@deco
def decorated(a=len([1])): return a, len([1])
print(decorated())
ns = {}
exec("def f(x): return len(x)\nr = f([1]), len([1])", ns); print(ns['r'], ns['__builtins__'] is vars(real))
ns = {'__builtins__': mine}
exec("def f(x): return len(x)\nr = f([1]), len([1])", ns); print(ns['r'])
def inside():
    ns = {}
    exec("def f(x): return len(x)\nr = f([1]), len([1])", ns); return ns['r'], ns['__builtins__'] is mine, eval('len([1])', {}), eval('len([1])'), eval('(lambda: len([1]))()', {'__builtins__': real})
print(inside())
print(eval('len([1])'), eval('(lambda: len([1]))()'))
f2 = types.FunctionType(f.__code__, {}); print(f2.__builtins__ is vars(real), f2([1]))
f2 = types.FunctionType(f.__code__, globals()); print(f2.__builtins__ is mine, f2([1]))
__builtins__ = real
def g(x): return len(x)
print(g([1]), g.__builtins__ is vars(real), f([1]))
# without the name: those of the frame that makes the function
del __builtins__
def h(x): return len(x)
print(h([1]), h.__builtins__ is vars(real))
def under():
    def k(x): return len(x)
    return k
print(under()([1]))
__builtins__ = {'print': print}
def few(): return abs(1)
show('few', few)
def fewclass():
    class X: pass
    return X
show('fewclass', fewclass)
def fewimport(): import os
show('fewimport', fewimport)
def fewassert(): assert 0, 'no'
show('fewassert', fewassert)
def made():
    def k(): return abs(1)
    return k
del __builtins__
show('few inner', made())
__builtins__ = {'print': print}
def m2():
    def k(): return abs(1)
    return k
del __builtins__
show('kept inner', m2())
__builtins__ = real
