# An instance of a subclass of tzinfo that takes object's __reduce__ (dateutil.tz.tzlocal does) must be copied and pickled.
import copy, datetime, pickle
class A(datetime.tzinfo):
    __reduce__ = object.__reduce__
class B(datetime.tzinfo):
    pass
class L(list):
    __reduce__ = object.__reduce__
for c in A, B, L:
    for f in copy.copy, lambda x: pickle.loads(pickle.dumps(x)), lambda x: x.__reduce_ex__(4)[0].__name__:
        try: print(c.__name__, type(f(c())).__name__)
        except Exception as e: print(c.__name__, type(e).__name__, e)
