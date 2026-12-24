# `in` on an object whose __iter__ raises TypeError: CPython puts its own message in place of it.
class C:
    def __iter__(self): raise TypeError("C objects are not iterable")
class D:
    def __iter__(self): raise ValueError("no")
for c in C, D:
    try: 1 in c()
    except Exception as e: print(type(e).__name__, e)
import operator
try: operator.countOf(C(), 1)
except Exception as e: print(type(e).__name__, e)
try: operator.indexOf(C(), 1)
except Exception as e: print(type(e).__name__, e)
