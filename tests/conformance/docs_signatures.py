# The text and the signature of functions, methods and classes written in C.
import _csv, _decimal, _hashlib, _md5, _socket, _statistics, array, builtins, collections, dis, functools, inspect, itertools, multiprocessing.synchronize as s
import os, signal, sys, typing, weakref, xml.etree.ElementTree as E

def sig(f):
    try: return str(inspect.signature(f))
    except ValueError: return "none"
for f in (*((os.getrandom, os.copy_file_range) if sys.platform == "linux" else ()), dis.stack_effect, E.Element.find, E.XMLParser.feed, s._multiprocessing.SemLock.acquire, _statistics._normal_dist_inv_cdf,
          _decimal.getcontext, _decimal.localcontext, list.__format__, array.array.__init__, bytes.__sizeof__, _hashlib.HASH.digest, _hashlib.HASHXOF.digest, typing.TypeAliasType.__or__):
    print(f.__name__, sig(f), (f.__doc__ or "None").split("\n")[0])
# a text of a class and one of a function under the same name; none, or an empty one
print(repr(type(_csv.reader([])).__doc__[:12]), repr(_csv.reader.__doc__.strip()[:12]), _md5.MD5Type.__doc__, _md5.md5.__doc__[:12], _socket.socket.__doc__[:14])
print(repr(s._multiprocessing.SemLock.handle.__doc__), typing.TypeAliasType.__doc__[:11], UnicodeDecodeError.reason.__doc__)
for m in builtins, sys, itertools: print(m.__doc__.split("\n")[0], len(m.__doc__))
for f in sys.audit, sys.breakpointhook, _decimal.setcontext: print(f.__doc__.split("\n")[0], f.__module__, f.__self__.__name__)
print(_decimal.__name__, _decimal.__spec__.name)

# found with them
class C:
    def __divmod__(self, o): return "divmod", o
    def __rdivmod__(self, o): return "rdivmod", o
    def __call__(self): pass
c = C(); p = weakref.proxy(c)
print(divmod(p, 2), divmod(2, p), p.__divmod__(3))
class D(collections.deque):
    def __len__(self): return 0
print(bool(D([1])), hasattr(collections.deque, "__bool__"))
print(repr(signal.ItimerError), hasattr(UnicodeError(), "reason"))
for f in (lambda: reversed[int], lambda: type(functools.lru_cache(len))[int], lambda: _csv.Dialect().__reduce__(), lambda: next(os.scandir("/")).__reduce_ex__(2)):
    try: print(f())
    except TypeError as e: print(e)
