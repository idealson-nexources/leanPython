# Any object may stand under `__builtins__`: a module, a mapping, or what cannot be asked, which is said when a name is looked up and not before.
import types, sys
real = __builtins__
def show(label, f):
    try: print(label, f())
    except BaseException as e: print(label, type(e).__name__, e)
def create():
    def k(x=0): return len([1])
    return k
class D(dict):
    def __getitem__(self, k): return lambda x: ('D', k)
class M(dict):
    def __missing__(self, k): return lambda x: ('M', k)
class Mod(types.ModuleType): pass
class G:
    def __getitem__(self, k):
        if k == 'len': return lambda x: 'G'
        raise KeyError(k)
mod = types.ModuleType('mod'); mod.len = lambda x: 'mod'
sub = Mod('sub'); sub.len = lambda x: 'sub'
for name, v in [('D', D()), ('M', M()), ('mod', mod), ('sub', sub), ('G', G()), ('proxy', types.MappingProxyType({'len': lambda x: 'proxy'})), ('int', 5), ('None', None), ('str', 'x'), ('list', []), ('tuple', ()), ('func', show), ('cls', int), ('float', 1.5), ('emptyproxy', types.MappingProxyType({}))]:
    __builtins__ = v
    k = create()
    __builtins__ = real
    b = k.__builtins__
    print(name, b is v, b is getattr(v, '__dict__', 0), type(b).__name__)
    show(name, k)
    show(name + ' name', lambda: type(eval('abs', {'__builtins__': v})).__name__)
    show(name + ' const', lambda: eval('1', {'__builtins__': v}))
    show(name + ' def', lambda: exec('def f(): return 1\nr = f()', {'__builtins__': v}))
    show(name + ' len', lambda: eval('(lambda: len([1]))()', {'__builtins__': v}))
class GD(dict):
    def __getitem__(self, k): return dict.__getitem__(self, k)
g = GD(__builtins__={'len': lambda x: 'in GD', '__build_class__': real.__build_class__}, __name__='x')
exec("def f(): return len([1])\nclass C:\n    n = len([1])\n    def m(self): return len([1])", g)
print(g['f'](), g['f'].__builtins__ is g['__builtins__'], g['f'].__globals__ is g, g['C'].n, g['C']().m())
g['__builtins__'] = {'len': lambda x: 'new'}
g2 = types.FunctionType(g['f'].__code__, g)
print(g2(), g2.__globals__ is g, g2.__builtins__ is g['__builtins__'], g['f']())
class K(str):
    def __hash__(self): return hash('__builtins__')
    def __eq__(self, o): return o == '__builtins__'
ns = {K('zz'): {'len': lambda x: 'K'}}
print(types.FunctionType((lambda: len([1])).__code__, ns)())
class Bad(str):
    def __hash__(self): return hash('__builtins__')
    def __eq__(self, o): raise ValueError('asked')
ns = {Bad('zz'): 1}
show('bad key', lambda: types.FunctionType((lambda: len([1])).__code__, ns))
__builtins__ = mod
def swaps():
    global __builtins__
    k = create()
    __builtins__ = real
    return k(), create()()
print(swaps())
