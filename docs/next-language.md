# Next work on the language

What still differs from CPython 3.12.16 in the language, the built-in types and the modules: the work list of whoever goes on with them. Speed and memory have their own page (`speed.md`).

- Each program was run on both on 24 December 2026, at commit `802f330`. The outputs are written by a script: `python3 tests/gaps.py CPYTHON LEANPYTHON [word of a title]` runs the programs and writes them again. ` / ` stands for a new line; of a traceback only the last line is kept.
- The order: first what a real program can meet, then extensions in C, then what is short to correct, then the limits of the design.
- When a program gives CPython's output: put it in `tests/conformance/`, remove the entry here, and take the matching lines out of `README.md` ("Known limitations") and `tests/cpython/known.txt`. Add what you find.
- Files are those of `LeanPython/VM/`. Causes were read in the code unless "a guess" is said; none of the corrections below was tried unless it says so.

## 1. What a program can meet

### 1.1 `-b` and `-bb` say nothing

```python
# options: -bb
print("a" == b"a")
```

```text
CPython: BytesWarning: Comparison between bytes and string
here:    False
```

`sys.flags.bytes_warning` and the warning filter are right (`Lib/Sys.lean`, `warnList`); nothing raises the warning. CPython warns when text is compared with bytes, bytes with an integer, for `str(b"")`, and for a key found in a dict by an equal hash. Files: `Ops.lean` (equality), `Strings.lean` (`str`), `Containers.lean`. The test must cost nothing without the option: look at a flag only once the types are known to differ.

### 1.2 A weak reference lives as long as `vars(o)`

```python
import weakref
class C: pass
o = C(); r = weakref.ref(o); d = vars(o)
del o; print(r() is None)
o = C(); r = weakref.ref(o); d = vars(o); o.__dict__ = {}
del o; print(r() is None)
```

```text
CPython: True / True
here:    False / False
```

`__del__` runs at the right time; only weak references wait. The instance and its `__dict__` are one cell. The correction would be a cell of its own at the first `__dict__` (`fwd` exists in `Value.lean`), but every access to an attribute then takes the long way: measure it.

### 1.3 Finalizers: when they run

```python
n = 0
class A:
    x = 1
    def __del__(self):
        global n; n += 1
print((A().x, n))
```

```text
CPython: (1, 1)
here:    (1, 0)
```

What only a part of an expression held is finalized before the next call or statement, not before the next operation. `attention`, `attendHook` (`Obj.lean`).

```python
import sys
class A:
    def __del__(self): print(sys._getframe(1).f_code.co_name)
def f():
    a = A()
    a = None
f()
```

```text
CPython: f
here:    <module>
```

What the last statement of a function released is finalized once the function is left, so a `ResourceWarning` names the line of the caller. A correction was written and withdrawn: `docs/language.md`, "What remains", point 4, says why.

### 1.4 Finalizers: in what order

```python
class A:
    def __init__(self, n): self.n = n
    def __del__(self): print(self.n, end=" ")
d = {1: A("a"), 2: A("b")}; del d; print("dict")
class O: pass
o = O(); o.a = A("a"); o.b = A("b"); del o; print("attributes")
def f(): a = A("a"); b = A("b"); raise ValueError
try: f()
except ValueError: pass
print("function that raised")
def g(): a = A("a"); b = A("b"); yield
x = g(); next(x); x.close(); print("generator closed")
x = g(); next(x); del x; print("generator dropped")
```

```text
CPython: a b dict / a b attributes / a b function that raised / a b generator closed / a b generator dropped
here:    b a dict / b a attributes / b a function that raised / b a generator closed / b a generator dropped
```

Lists, tuples, and functions and generators that end normally are as in CPython. Lean frees the array of a dict or of a frame from its end. `Dict` (`Value.lean`), frames and `genFull` (`Eval.lean`).

```python
import weakref
class O: pass
o = O(); l = [weakref.ref(o, lambda r: print("called")), o]; del o
del l; print("end")
```

```text
CPython: called / end
here:    end
```

All that a container holds is released before the first finalizer or callback runs, so the reference is gone too.

### 1.5 Special methods that do not count their arguments

```python
import itertools, collections, decimal, datetime
D = decimal.Decimal
for f in (lambda: D(1).__add__()), (lambda: D(1).__hash__(1)), (lambda: itertools.chain.__class_getitem__()), (lambda: collections.deque.__class_getitem__(1, 2)), (lambda: datetime.date(1, 1, 1).__sub__()):
    try: print(f())
    except TypeError as e: print("TypeError", e)
```

```text
CPython: TypeError expected 1 argument, got 0 / TypeError expected 0 arguments, got 1 / TypeError chain.__class_getitem__() takes exactly one argument (0 given) / TypeError deque.__class_getitem__() takes exactly one argument (2 given) / TypeError expected 1 argument, got 0
here:    NotImplemented / 1 / itertools.chain[None] / collections.deque[1] / NotImplemented
```

Worse, Lean writes `Error: index out of bounds` and a backtrace of C on the standard error. These methods are registered with `reg` and read `a[1]!` without a check. Best corrected at one place: let `reg` know how many arguments a special name takes. `int`, `list`, `dict` and `str` count well. Seen also in `classmethod(1).__get__()` and `property().__get__()`; try every method of every type with too few and too many arguments.

### 1.6 Constants missing in `socket`

```python
import socket
names = "IPV6_DONTFRAG IPV6_PATHMTU IPV6_RECVPATHMTU IP_BIND_ADDRESS_NO_PORT TCP_FASTOPEN_CONNECT TCP_NOTSENT_LOWAT TCP_ULP TCP_REPAIR_WINDOW TCP_CC_INFO TCP_INQ TCP_TX_DELAY TCP_ZEROCOPY_RECEIVE TCP_MD5SIG_EXT TCP_SAVED_SYN IPPROTO_MPTCP SOL_RDS AF_QIPCRTR"
print(*[n for n in names.split() if not hasattr(socket, n)])
```

```text
CPython: 
here:    IPV6_DONTFRAG IPV6_PATHMTU IPV6_RECVPATHMTU IP_BIND_ADDRESS_NO_PORT TCP_FASTOPEN_CONNECT TCP_NOTSENT_LOWAT TCP_ULP TCP_REPAIR_WINDOW TCP_CC_INFO TCP_INQ TCP_TX_DELAY TCP_ZEROCOPY_RECEIVE TCP_MD5SIG_EXT TCP_SAVED_SYN IPPROTO_MPTCP SOL_RDS AF_QIPCRTR
```

CPython has those that the headers of the system define when it is built (here Ubuntu 24.04). The table is in `Lib/Socket.lean`; compare all of `vars(socket)`.

### 1.7 Functions without a signature

```python
import inspect, os, dis, xml.etree.ElementTree as E, multiprocessing.synchronize as s
for f in os.getrandom, dis.stack_effect, E.Element.find, E.XMLParser.feed, s._multiprocessing.SemLock.acquire:
    try: print(inspect.signature(f))
    except ValueError as e: print("no signature")
```

```text
CPython: (size, flags=0) / (opcode, oparg=None, /, *, jump=None) / (self, /, path, namespaces=None) / (self, data, /) / (self, /, block=True, timeout=None)
here:    no signature / no signature / no signature / no signature / no signature
```

Their `__doc__` is `None` too. `docs.txt` was made by a CPython without `getrandom` and `copy_file_range`, and the list `MODS` of `tools/docs.py` lacks `_elementtree`, `_multibytecodec`, `_multiprocessing`, `_opcode`, `_posixshmem`, `_statistics` and `spwd`. Add them, run it with a CPython built here (`tests/final/setup.sh python`), read the differences, and delete the compiled module that includes the table. `_asyncio.Task` misses 7 of its methods because it inherits them from `Future` (3.2).

### 1.8 Source nested more than 2,000 times

```python
def deepest(f):
    lo, hi = 1, 6000
    while lo < hi:
        m = (lo + hi + 1) // 2
        try: compile(f(m), "s", "exec"); lo = m
        except (SyntaxError, MemoryError) as e: hi = m - 1; said = e
    return lo, type(said).__name__, str(said)[:44]
print(deepest(lambda n: "not " * n + "1"))
print(deepest(lambda n: "lambda: " * n + "1"))
print(deepest(lambda n: "if 0: pass\n" + "elif 0: pass\n" * n))
print(deepest(lambda n: "1" + "**1" * n))
print(deepest(lambda n: "(" * n + ")" * n))
```

```text
CPython: (5968, 'MemoryError', 'Parser stack overflowed - Python source too ') / (2984, 'MemoryError', 'Parser stack overflowed - Python source too ') / (5965, 'MemoryError', 'Parser stack overflowed - Python source too ') / (2984, 'MemoryError', 'Parser stack overflowed - Python source too ') / (200, 'SyntaxError', 'too many nested parentheses (s, line 1)')
here:    (2000, 'SyntaxError', 'invalid syntax (s, line 1)') / (2000, 'SyntaxError', 'invalid syntax (s, line 1)') / (2000, 'SyntaxError', 'invalid syntax (s, line 2002)') / (2000, 'SyntaxError', 'invalid syntax (s, line 1)') / (200, 'SyntaxError', 'too many nested parentheses (s, line 1)')
```

Programs written by programs have long chains of `elif`. `deeper` in `Parse.lean` stops at 2,000; `Grammar.lean`, which then looks for the message, goes to 6,000 as CPython does, finds nothing wrong, and so the message is `invalid syntax`. Raise the first bound once the stack is known to hold, in a thread too, and read a chain of `elif` in a loop.

### 1.9 Data nested very deep

```python
import types
def nest(f, n):
    x = f(None)
    for _ in range(n - 1): x = f(x)
    return x
def last(g):
    r = 0
    for n in 400, 900, 2000, 4000, 9000:
        try: g(n); r = n
        except RecursionError: break
    return r
for f in lambda x: [x], lambda x: (x,), lambda x: {1: x}, lambda x: frozenset([x]), lambda x: types.MappingProxyType({1: x}):
    print(last(lambda n: repr(nest(f, n))), end=" ")
print(last(lambda n: nest(lambda x: [x], n) == nest(lambda x: [x], n)), last(lambda n: nest(lambda x: frozenset([x]), n) == nest(lambda x: frozenset([x]), n)))
```

```text
CPython: 9000 9000 9000 4000 4000 9000 9000
here:    900 900 900 900 400 900 900
```

CPython 3.12 counts the calls made in C apart (`C_RECURSION_LIMIT`, 10,000); `sys.setrecursionlimit` is about functions written in Python only. Here one count serves for both. For `frozenset` and `mappingproxy` this began with `3a2a238`, in the freeze `ed43d48`: before it, no count stopped sets. **To be corrected first.** With it: `isinstance(x, t)` and `issubclass`, where `t` is a tuple nested without end, in a thread that C code started with a small stack, end the process sooner than in CPython: from about 1,550 levels with 256 KB (CPython: 4,010), about 7,000 with 1 MB (CPython raises `RecursionError`); never with 8 MB.

`a == a`, for data nested 100,000 times, is `True` in CPython, which asks first whether two items are the same object; `Ops.lean` goes down and raises `RecursionError`. In a thread, `hash` of such data raises `RecursionError` here too, where CPython uses the stack of C until it crashes: nothing to correct.

### 1.10 Numbers, texts, ranges and slices have no identity

```python
a = float("nan"); print(a is float("nan"))
x = "".join(["mis", "sing"]); print(x is "".join(["mis", "sing"]))
print(len({id(v): v for v in [float("1.5"), float("1.5")]}))
import sys; big = 12345; print(sys.getrefcount(big) < 100)
```

```text
CPython: False / False / 2 / True
here:    True / True / 1 / False
```

A choice of the design: `Value` holds them without a cell (`Value.is`, `Value.lean`). Texts and floats used as marks ("nothing given") are the case that a program can meet; 6 tests of pandas ask for it, and the tests of CPython's suite that `known.txt` marks so. An identity for all of them costs a cell for each number: do not try without measuring first.

### 1.11 What is finalized when the program ends

```python
import threading, time
class R:
    def __init__(self, n): self.n = n
    def __del__(self): print("del", self.n)
r = R("global")
c = [R("cycle")]; c[0].me = c[0]; del c
def f(x):
    while True: time.sleep(.01)
threading.Thread(target=f, args=(R("argument"),), daemon=True).start(); time.sleep(.1); print("end")
```

```text
CPython: end / del cycle
here:    end / del global / del argument / del cycle
```

Two differences. What a daemon thread still holds, and the globals that its functions refer to, stay as they are in CPython: their finalizers never run. Without the thread, CPython collects the cycles first, while the modules are whole, and clears the modules afterwards (`Py_FinalizeEx`): `del cycle / del global`; here it is the other way round. Found on 24 December 2026 by `s3fs` and `openai` with `-W always`.

## 2. Extensions in C

| Subject | What happens | Where |
|---|---|---|
| `numba` 0.68.1 | A compiled function crashes the process at its second call: C keeps an address without a reference | README, "Known faults"; correction on the branch `stay` of GitHub (five commits on `acc1534`), to be built and checked: `docs/c-api.md` |
| Watchers of dicts, functions and code objects | `NotImplementedError` | `Capi/Dict.lean` (`noWatch`), `Capi/Frame.lean` (`noWatchers`); model: `Capi/Watch.lean`; draft, never compiled as a whole: branch `watchers` |
| PEP 523 (`_PyInterpreterState_SetEvalFrameFunc`) | refused; `torch.compile` and debuggers use it | `docs/language.md`, point 6 |
| `PyFunction_SetVectorcall` | `NotImplementedError` | `Capi/Frame.lean` |
| Capsules `datetime.datetime_CAPI`, `_socket.CAPI`, `pyexpat.expat_CAPI`, `_curses._C_API` | absent until the first extension is loaded (3.1) | `Capi/Datetime.lean` and its neighbours |
| A class that C code has seen | never ends (3 KB each) | `Capi/Type.lean` |
| Suites of packages: `greenlet` 1 test, `gevent` 3, `multidict` 13, `pandas` 6 | fail here and not with CPython | `tests/packages/suites.txt`, last column |
| Embedding: `pyvenv.cfg` beside the program | not read, `test_embed.test_init_pyvenv_cfg` | `Interpreter/Embed.lean` |
| `id()` of a class is not the address of its type, `id()` of a text or number no address at all | `ctypes` code that writes the slots of a built-in type ends the process (`forbiddenfruit`: `curse(int, "__add__", f)`) | `Capi/Type.lean`; the branch `stay` changes the first |
| `_PyRuntime`, private functions of the parser, version tags of dicts and types, `PyUnstable_GC_VisitObjects`, writing into a tuple that the program holds, the hash seed in `PyConfig` | absent, or not as in CPython | one line for each in `tests/cpython/known.txt` |

`docs/c-api.md`, "Not done", has the causes and the order.

## 3. Short corrections

### 3.1 Attributes and types

```python
import types, weakref, sqlite3, posix, _datetime
def t(f):
    try: return f()
    except Exception as e: return type(e).__name__
class N:
    def __divmod__(s, o): return "divmod"
n = N()
print("divmod of a proxy:", t(lambda: divmod(weakref.proxy(n), 1)))
print("GeneratorType[int]:", t(lambda: types.GeneratorType[int]), "reversed[int]:", t(lambda: reversed[int]))
print("enable_load_extension:", hasattr(sqlite3.Connection, "enable_load_extension"))
print("names of posix:", [n for n in dir(posix) if n == "$"], "datetime_CAPI:", hasattr(_datetime, "datetime_CAPI"))
```

```text
CPython: divmod of a proxy: divmod / GeneratorType[int]: TypeError reversed[int]: TypeError / enable_load_extension: False / names of posix: [] datetime_CAPI: True
here:    divmod of a proxy: TypeError / GeneratorType[int]: generator[int] reversed[int]: reversed[int] / enable_load_extension: True / names of posix: ['$'] datetime_CAPI: False
```

- `__divmod__` is missing in `ProxyType` and `CallableProxyType`.
- `__class_getitem__` is too much in generators, coroutines, `reversed` and the wrapper of `lru_cache`.
- CPython has `enable_load_extension` only when built with `--enable-loadable-sqlite-extensions`, as distributions do: keep it.
- The name `$` comes from a place kept in the list of `Lib/Posix.lean`.

### 3.2 Members that a class inherits instead of having them

```python
import io, _asyncio, types, collections, functools
def own(c, *names): return [n for n in names if n not in vars(c)]
print(own(super, "__repr__"), own(ValueError, "__new__"), own(UnicodeDecodeError, "start", "object"), own(_asyncio.Task, "result", "done", "__await__"), own(types.MethodType, "__eq__", "__hash__", "__repr__"), own(collections.OrderedDict, "__iter__", "__setitem__"), own(functools.partial, "__setattr__"))
print("encoding" in dir(UnicodeError), "__format__" in vars(list), "__sizeof__" in vars(tuple))
```

```text
CPython: [] [] [] [] [] [] [] / False False False
here:    ['__repr__'] ['__new__'] ['start', 'object'] ['result', 'done', '__await__'] ['__eq__', '__hash__', '__repr__'] ['__iter__', '__setitem__'] ['__setattr__'] / True True True
```

Seen by programs that read `vars(cls)` (`inspect.classify_class_attrs`, `pydoc`). For a full list, compare `vars` of all classes of all modules on both.

### 3.3 `classmethod(len)` and `types.MethodType(len, x)`

```python
import types
m = types.MethodType(len, [1, 2]); print(type(m).__name__, m(), getattr(m, "__func__", None))
```

```text
CPython: method 2 <built-in function len>
here:    builtin_function_or_method 2 None
```

A bound built-in function is kept as `.meth _ (.bi _ 0 _)`; `typeOf` (`Obj.lean`) takes it for a built-in method. Do not mix it up with the functions that modules in C bind to themselves.

### 3.4 A subclass of `super` with its own `__init__`

```python
class S(super):
    def __init__(self, a, b, more): super().__init__(a, b); self.more = more
class A:
    def f(self): return "A.f"
class B(A):
    def f(self): s = S(B, self, 7); return s.f(), s.more
try: print(B().f())
except TypeError as e: print("TypeError", e)
```

```text
CPython: ('A.f', 7)
here:    TypeError super() expected at most 2 arguments, got 3
```

Our `super` takes its arguments in `__new__` and its `__init__` does nothing (`superT` in `Objects.lean`); CPython takes them in `__init__`.

### 3.5 `__getattr__` given to the class while a property fails

```python
class C:
    @property
    def x(self):
        C.__getattr__ = lambda self, name: "from __getattr__"
        raise AttributeError("no x")
try: print(C().x)
except AttributeError as e: print("AttributeError", e)
```

```text
CPython: AttributeError no x
here:    from __getattr__
```

CPython chose the slot of the type before the property ran; `getattr?` (`Obj.lean`) and `fetchLast` (`Eval.lean`) look for `__getattr__` after.

### 3.6 `1 << n` when `n` is huge

```python
import resource
resource.setrlimit(resource.RLIMIT_AS, (4 << 30, 4 << 30))
for f in (lambda: 1 << 10**11), (lambda: 1 << 10**20):
    try: f()
    except (MemoryError, OverflowError) as e: print(type(e).__name__, e)
```

```text
CPython: MemoryError  / OverflowError too many digits in integer
here:    OverflowError too many digits in integer / OverflowError too many digits in integer
```

`.lShift` in `Ops.lean` raises above 2^34; CPython refuses only what cannot be counted (`10**20`), and otherwise asks for the memory.

### 3.7 The rest of the tests that name an exact object

```python
import ast, subprocess, sys
t = (1, "x"); m = ast.fix_missing_locations(ast.Expression(ast.Constant(t)))
print("constant of a tree:", eval(compile(m, "f", "eval")) is t)
class T(str): pass
def f(**k): return [type(x).__name__ for x in k]
print("name of a keyword:", f(**{T("a"): 1}))
import unicodedata
unicodedata.normalize = lambda *a: "%"
print("normalize:", ast.parse("\u03d5 = 1").body[0].targets[0].id)
p = "a = b'abc'; b = (b'abc', 1); print(a is b[0])"
print("bytes:", subprocess.run([sys.executable, "-X", "adaptive", "-c", p], capture_output=True, text=True).stdout.strip())
class K:
    def __hash__(self): return hash("attr")
    def __eq__(self, o): print("key compared"); return NotImplemented
class C: pass
c = C(); c.__dict__[K()] = 1; print(hasattr(c, "attr"))
```

```text
CPython: constant of a tree: True / name of a keyword: ['T'] / normalize: % / bytes: True / key compared / False
here:    constant of a tree: False / name of a keyword: ['str'] / normalize: φ / bytes: False / False
```

The tree and `normalize`: `docs/language.md`, point 2. Names of keywords are kept as plain text. `bytes` with `-X adaptive`: point 7. For the last, attributes are looked up without running Python code (`Dict.getStr?`).

### 3.8 Texts of errors

```python
for f in (lambda: enumerate()), :
    try: f()
    except TypeError as e: print(e)
```

```text
CPython: enumerate() missing required argument 'iterable'
here:    enumerate() missing required argument 'iterable' (pos 1)
```

The one left of those that the tests of 24 December 2026 compared.

### 3.9 Two keyword names with the same text

```python
class K(str):
    def __hash__(self): return 12345
def f(**k): return list(k.values())
print(f(**{"a": 1, K("a"): 2}))
```

```text
CPython: [1, 2]
here:    [2]
```

A value is lost without a word; in code that is traced, the same call raises `TypeError` (`kwOf` in `Bytecode/Run.lean`; `evalKw` in `Eval.lean` does not look). **To be corrected first**: both values, or the same error everywhere. Found with the tests of `multidict`.

## 4. Limits of the design

Correct one only if a program needs it.

### 4.1 Private characters in place of surrogates

```python
print(chr(0xF1800) == "\ud800", sorted(["\ud800", "\uffff", "\U00010000"])[0] == "\ud800")
```

```text
CPython: False True
here:    True False
```

Lean's characters exclude surrogates: they stand at U+F1800 to U+F1FFF (`surrBase`, `Ops.lean`). The order at least can be corrected: `<` and `sort` compare the private characters, while `hashWide` in `Value.lean` already puts the true ones back.

### 4.2 Collector, sizes, descriptors

```python
import gc, sys, os
class C: pass
gc.collect(); a = C(); a.a = a; gc.collect(1); gc.collect(1); del a
print("collect(0):", gc.collect(0), "id() used again:", len({id(object()) for _ in range(100)}) < 5)
print("sizes:", sys.getsizeof(C), sys.getsizeof([1, 2, 3]), sys.getsizeof(vars(C())), sys.getsizeof(type))
print("first descriptor:", os.open("/dev/null", os.O_RDONLY))
print("frozen:", __import__("_imp").is_frozen("os"), type(__import__("json").__spec__.loader).__name__)
```

```text
CPython: collect(0): 0 id() used again: True / sizes: 1704 88 288 432 / first descriptor: 3 / frozen: True SourceFileLoader
here:    collect(0): 1 id() used again: False / sizes: 1080 80 64 1080 / first descriptor: 10 / frozen: False EmbeddedLoader
```

The collector has no generations: `gc.collect(0)` finds all the garbage. The memory of an object that ended is not given at once to the next one. The runtime of Lean opens its own descriptors first. The library is in the binary, with a loader of its own. All of this is in the README.

A program that closes all its descriptors to become a daemon (`os.closerange(3, 1024)`) works: threads, `subprocess`, `asyncio`, signals and imports were tried after it.

### 4.3 `tracemalloc` and `perf`

```python
import sys, tracemalloc
tracemalloc.start()
a = [
    b"x" * 100000,
]
print([x.traceback[0].lineno for x in tracemalloc.take_snapshot().statistics("lineno") if x.size > 90000])
try: sys.activate_stack_trampoline("perf"); print(sys.is_stack_trampoline_active())
except ValueError as e: print("ValueError", e)
```

```text
CPython: [4] / True
here:    [3] / ValueError perf trampoline not available
```

What a statement of several lines makes is counted at its first line. `perf` would need code of the machine made for each function, which a tree has not.

### 4.4 Others, without a program here

- A function that already runs when `sys.settrace` is called by another function gets no `opcode` event (`test_sys_settrace`, `test_09`): `docs/language.md`, point 1.
- Interpreters of one process share one lock: they never run Python code at the same time, also when they ask for their own (`Lib/Thread.lean`, `Lib/Interps.lean`).
- Conversions between integers and text never call `_pylong`.
- A collection that begins while a traced generator is resumed sees its frame (`test_frame`, `test_sneaky_frame_object`): `docs/language.md`, point 3.
- `nis`, `_testcapi`, `_testinternalcapi` in part and `_xxtestfuzz` are absent.
- An object that its finalizer brought back, whose class has no room for a mark, is not finalized a second time; the parts of a cycle are emptied in another order.

## 5. No longer different

Named in older lists; a program for each gave the same on both on 24 December 2026: `line_iterator` and `positions_iterator` that can be made, `_ssl._SSLContext` with an unknown keyword, `opcode` events in a function that names `settrace`.

## How to look for more

1. The failures of the measure: `tests/final/results/`, and the reasons `limit` and `todo` of `tests/cpython/known.txt`, one by one.
2. The same program on both, for every function and method of a module: names, `vars` of classes, signatures, wrong numbers and types of arguments, empty and huge values. CPython 3.12.16 comes from `tests/final/setup.sh python`.
3. The suites of packages (`tests/packages/`): a difference there is one that a user meets.
