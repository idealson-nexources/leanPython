# types.MethodType made from a function written in C; shifts whose result has no place
import types, functools, inspect, weakref, operator
m = types.MethodType(len, [1, 2])
print(type(m), type(m) is types.MethodType, m(), m.__func__ is len, m.__self__, m, m.__name__, m.__qualname__, m.__doc__ == len.__doc__, m.__module__)
print(m == types.MethodType(len, m.__self__), m == types.MethodType(len, []), m != len, hash(m) == hash(types.MethodType(len, m.__self__)), m == m.__self__.__len__)
print(isinstance(m, types.BuiltinFunctionType), inspect.ismethod(m), inspect.isbuiltin(m), inspect.isroutine(m), callable(m))
class A:
    pass
a = A(); a.show = types.MethodType(repr, 5); print(a.show())
A.size = types.MethodType(len, "abc"); print(A().size(), A.size())
for f, x in (str.upper, "abc"), (str.__add__, "x"), (operator.itemgetter(1), "xyz"), (dict.fromkeys, "ab"), (int, "12"), (max, [3, 9]), (types.MethodType(max, 4), 8), (print, "printed"):
    n = types.MethodType(f, x)
    try: print(type(n).__name__, n.__func__ is f, n("y") if f is str.__add__ else n())
    except TypeError as e: print("TypeError", e)
w = weakref.ref(m); print(w() is m); del m; print(w())
m = types.MethodType(len, "abc"); print(functools.partial(m)(), list(map(types.MethodType(operator.add, 10), [1, 2])))
for x in "nothing", "__defaults__", "__text_signature__", "__self__":
    try: print(getattr(m, x))
    except AttributeError as e: print(e)
try: m(1)
except TypeError as e: print(e)
try: types.MethodType(len, None)
except TypeError as e: print(e)
for n in 10**20, 69175290276410818349, 2**70:
    try: 1 << n
    except (MemoryError, OverflowError) as e: print(type(e).__name__, e)
for n in 10**15, 69175290276410800000, 2**61:
    try: 3 << n
    except (MemoryError, OverflowError) as e: print(type(e).__name__, e)
print(0 << 10**30, 0 << 2**70)
