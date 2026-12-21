class AppError(Exception):
    def __init__(self, code, msg):
        super().__init__(msg)
        self.code = code
class Sub(AppError): pass
try:
    raise Sub(42, "bad")
except AppError as e:
    print(type(e).__name__, e.code, e, e.args, repr(e))
try:
    {}["k"]
except LookupError as e:
    print(type(e), repr(e), str(e))
try:
    1 / 0
except ArithmeticError as e:
    print(e, e.args)
try:
    try:
        raise ValueError("a")
    except ValueError as e:
        raise RuntimeError("b") from e
except RuntimeError as e:
    print(repr(e.__cause__), e.__context__ is e.__cause__)
def f():
    try:
        return "try"
    finally:
        print("fin")
print(f())
def g():
    for i in range(3):
        try:
            if i == 1: continue
            print(i)
        finally:
            print("f", i)
    else:
        print("else")
g()
try:
    pass
except: print("no")
else: print("else")
finally: print("finally")
try:
    raise ValueError("x", 1)
except (TypeError, ValueError) as e:
    print(e, e.args)
class Ctx:
    def __init__(self, s): self.s = s
    def __enter__(self): print("enter"); return self
    def __exit__(self, t, v, tb):
        print("exit", t.__name__ if t else None, v); return self.s
with Ctx(True) as c: raise KeyError("q")
print("after")
try:
    with Ctx(False): raise KeyError("q")
except KeyError as e: print("prop", e)
try:
    try: raise ValueError("orig")
    except ValueError:
        raise
except Exception as e: print("reraised", e)
print(issubclass(FileNotFoundError, OSError), issubclass(KeyError, Exception), IOError is OSError)
try: int("abc")
except ValueError as e: print(e)
try: [].pop()
except IndexError as e: print(e)
try: [1][5]
except IndexError as e: print(e)
try: "a" + 1
except TypeError as e: print(e)
try: None.foo
except AttributeError as e: print(e)
try: undefined
except NameError as e: print(e)
try: assert 1 == 2, "msg"
except AssertionError as e: print(e)
err = ValueError("held"); print(repr(err), err.args, isinstance(err, Exception))
try:
    raise ExceptionGroup("eg", [ValueError(1), TypeError(2)])
except* ValueError as eg: print("ve", eg.exceptions)
except* TypeError as eg: print("te", eg.exceptions)
try: raise KeyError
except KeyError as e: print(repr(e))
print(ValueError.__name__, ValueError.__mro__)
e = Exception("n"); e.add_note("note"); print(e.__notes__)
