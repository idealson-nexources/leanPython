"""Print the text and the signature of every function, method and class of the modules in C: run it with both interpreters, then compare.

  for x in CPYTHON LEANPYTHON; do $x tests/arguments/signatures.py > $(basename $x).sig; done; diff *.sig
"""
import importlib, inspect, os, types
MODS = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../tools/docs.py")).read().split('MODS = """')[1].split('"""')[0].split()
def show(k, o):
    try: s = str(inspect.signature(o))
    except (ValueError, TypeError) as e: s = type(e).__name__
    d = getattr(o, '__doc__', None)
    if type(d) is not str and d is not None: d = type(d).__name__
    print(repr((k, s, getattr(o, '__text_signature__', '-'), d)))
seen = set()
def cls(m, c):
    if c in seen: return
    seen.add(c); k = c.__module__ + '.' + c.__qualname__; show(k, c)
    for n in dir(c):
        if n in ('__doc__', '__module__', '__class__', '__abstractmethods__','__weakref__'): continue
        try: show(k + '.' + n, inspect.getattr_static(c, n) if n in vars(c) else getattr(c, n))
        except AttributeError as e: print(repr((k, n, 'AttributeError')))
for m in MODS:
    try: mod = importlib.import_module(m)
    except ImportError as e: print(m, 'absent'); continue
    print(repr((m, mod.__doc__)))
    for n in sorted(vars(mod)):
        v = vars(mod)[n]
        if isinstance(v, type): cls(m, v)
        elif isinstance(v, types.BuiltinFunctionType): show(m + '.' + n, v)
