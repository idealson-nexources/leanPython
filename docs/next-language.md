# Next work on the language

What still differs from CPython 3.12.16 in the language, the built-in types and the modules: the work list of whoever goes on with them. Speed and memory have their own page (`speed.md`).

- Each program was run on both on 25 December 2026, on the version that joins the lots on memory (`e66a31d`) and on what changes during a call. The outputs are written by a script: `python3 tests/gaps.py CPYTHON LEANPYTHON [word of a title]` runs the programs and writes them again. ` / ` stands for a new line; of a traceback only the last line is kept.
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

### 1.6 Capsules that hold no pointer

```python
import pyexpat, unicodedata
print(hasattr(pyexpat, "expat_CAPI"), type(unicodedata._ucnhash_CAPI))
```

```text
CPython: True <class 'PyCapsule'>
here:    False <class 'PyCapsule'>
```

`_socket.CAPI`, `_curses._C_API` and `datetime.datetime_CAPI` are there from the start, and get what C code asks for when the C API starts (`capsules`, `Mod.lean`; `offer`, `Capi/Capsule.lean`). `unicodedata._ucnhash_CAPI` has only its name: `PyCapsule_Import` refuses it. `pyexpat.expat_CAPI` is absent: it is a table of the functions of the expat library, and the parser here is written in Lean. In CPython only `_elementtree` uses it; an extension of someone else that asks for it (`PyCapsule_Import("pyexpat.expat_CAPI", 0)`, `PyExpat_CAPSULE_NAME` of `pyexpat.h`) gets an `AttributeError` when it is imported. The other names and constants of the modules in C were compared with CPython's on Linux (Ubuntu 24.04) on 25 December 2026: none is missing.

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

Their `__doc__` is `None` too, and that of the modules `_gdbm`, `_opcode`, `_posixshmem`, `_statistics` and `spwd`. `docs.txt` was made by a CPython without `getrandom` and `copy_file_range`, and the list `MODS` of `tools/docs.py` lacks `_elementtree`, `_multibytecodec`, `_multiprocessing`, `_opcode`, `_posixshmem`, `_statistics` and `spwd`. Add them, run it with a CPython built here (`tests/final/setup.sh python`), read the differences, and delete the compiled module that includes the table. `_asyncio.Task` misses 7 of its methods because it inherits them from `Future` (3.2).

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
here:    (1999, 'SyntaxError', 'invalid syntax (s, line 1)') / (1999, 'SyntaxError', 'invalid syntax (s, line 1)') / (1999, 'SyntaxError', 'invalid syntax (s, line 2001)') / (1999, 'SyntaxError', 'invalid syntax (s, line 1)') / (200, 'SyntaxError', 'too many nested parentheses (s, line 1)')
```

Programs written by programs have long chains of `elif`. `deeper` in `Parse.lean` stops at 2,000; `Grammar.lean`, which then looks for the message, goes to 6,000 as CPython does, finds nothing wrong, and so the message is `invalid syntax`. Raise the first bound once the stack is known to hold, in a thread too, and read a chain of `elif` in a loop.

### 1.9 A slice nested very deep, compared with itself

```python
s = None
for _ in range(100000): s = slice(s)
try: print([s] == [s])
except RecursionError as e: print(e)
```

```text
CPython: True
here:    maximum recursion depth exceeded in comparison
```

CPython asks first whether two items are the same object. A slice has no address of its own here (1.10), so that `Ops.lean` goes down. In a thread, `hash` of data nested as deep raises `RecursionError` here, where CPython uses the stack of C until it crashes: nothing to correct.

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

## 2. Extensions in C

| Subject | What happens | Where |
|---|---|---|
| PEP 523 (`_PyInterpreterState_SetEvalFrameFunc`) | refused; `torch.compile` and debuggers use it | `docs/language.md`, point 6 |
| `PyFunction_SetVectorcall` | `NotImplementedError` | `Capi/Frame.lean` |
| `pyexpat.expat_CAPI` | absent (1.6) | `Lib/Expat.lean` |
| `_PyObject_GenericGetAttrWithDict` with a dict of the caller and `suppress` | an `AttributeError` raised by the `__get__` of a descriptor comes out; CPython forgets it and returns NULL without an exception | `genericGetAttrWithDict`, `Capi/TypeApi.lean` |
| An instance of a type of C whose `tp_alloc` fails | the exception is written to the standard error, and the instance is made without its block of C; CPython raises | `Capi/Type.lean`, where the block of a new instance is made |
| `PyType_FromSpec` and its kind, when `PyType_Ready` fails | the block of the type is not given back: a leak each time | `fromSpec`, `Capi/TypeApi.lean` |
| A class that C code has seen | never ends (3 KB each) | `Capi/Type.lean` |
| Suites of packages: `greenlet` 1 test, `gevent` 3, `multidict` 13, `pandas` 6 | fail here and not with CPython | `tests/packages/suites.txt`, last column |
| Embedding: `pyvenv.cfg` beside the program | not read, `test_embed.test_init_pyvenv_cfg` | `Interpreter/Embed.lean` |
| `id()` of a class is not the address of its type, `id()` of a text or number no address at all | `ctypes` code that writes the slots of a built-in type ends the process (`forbiddenfruit`: `curse(int, "__add__", f)`) | `Capi/Type.lean`; the branch `stay` changes the first |
| `_PyRuntime`, private functions of the parser, version tags of dicts and types, `PyUnstable_GC_VisitObjects`, writing into a tuple that the program holds, the hash seed in `PyConfig` | absent, or not as in CPython | one line for each in `tests/cpython/known.txt` |

`docs/c-api.md`, "Not done", has the causes and the order. The three lines on `suppress`, `tp_alloc` and `PyType_Ready` come from reading the code (25 December 2026): write the extension that shows each one first.

## 3. Short corrections

### 3.1 Attributes and types

```python
import types, weakref, sqlite3
def t(f):
    try: return f()
    except Exception as e: return type(e).__name__
class N:
    def __divmod__(s, o): return "divmod"
n = N()
print("divmod of a proxy:", t(lambda: divmod(weakref.proxy(n), 1)))
print("GeneratorType[int]:", t(lambda: types.GeneratorType[int]), "reversed[int]:", t(lambda: reversed[int]))
print("enable_load_extension:", hasattr(sqlite3.Connection, "enable_load_extension"))
print("the dict of int:", t(lambda: type(object.__getattribute__(int, "real")).__name__))
```

```text
CPython: divmod of a proxy: divmod / GeneratorType[int]: TypeError reversed[int]: TypeError / enable_load_extension: False / the dict of int: AttributeError
here:    divmod of a proxy: TypeError / GeneratorType[int]: generator[int] reversed[int]: reversed[int] / enable_load_extension: True / the dict of int: getset_descriptor
```

- `__divmod__` is missing in `ProxyType` and `CallableProxyType`.
- `__class_getitem__` is too much in generators, coroutines, `reversed` and the wrapper of `lru_cache`.
- `object.__getattribute__` on a built-in class: CPython keeps the dict of its static types elsewhere (in the interpreter), so the class seems to have nothing of its own. The classes of a program, and those made from a spec, are as here (`tests/conformance/class_own_attributes.py`).
- CPython has `enable_load_extension` only when built with `--enable-loadable-sqlite-extensions`, as distributions do: keep it.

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
import unicodedata
unicodedata.normalize = lambda *a: "%"
print("normalize:", ast.parse("\u03d5 = 1").body[0].targets[0].id)
p = "a = b'abc'; b = (b'abc', 1); print(a is b[0])"
print("bytes:", subprocess.run([sys.executable, "-X", "adaptive", "-c", p], capture_output=True, text=True).stdout.strip())
```

```text
CPython: constant of a tree: True / normalize: % / bytes: True
here:    constant of a tree: False / normalize: φ / bytes: False
```

The tree and `normalize`: `docs/language.md`, point 2. `bytes` with `-X adaptive`: point 7.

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

### 3.9 A buffer that is written only at the end

```python
import csv, io, struct
f = io.StringIO(); w = csv.writer(f)
class S:
    def __str__(self): w.writerow(["in"]); return "S"
w.writerow([1, S()]); print(repr(f.getvalue()))
b = bytearray(b"....")
try: struct.pack_into("4B", b, 0, 1, 2, "x", 4)
except struct.error: print(b)
```

```text
CPython: 'in\r\nin\r\n,S\r\n' / bytearray(b'\x01\x02\x00\x00')
here:    'in\r\n1,S\r\n' / bytearray(b'....')
```

`Lib/Csv.lean` and `Lib/Struct.lean` make the row, and the packed bytes, before they store them; CPython writes field after field into one buffer. For `csv` the line of CPython is a fault of its own, better left so. The other cases where an object changes while a call looks at it were compared in `tests/conformance/` (`containers_and_indices`, `sets_changed_by_eq`, `streams_and_arguments`, `buffers_in_use`, `shared_iterators`, `closed_descriptors`).

Two threads that share `enumerate(o)`, `iter(o)` or `reversed(o)`, whose items come from Python code, may get an item twice, in CPython as here: the place is read before the item is made and written after it.

`OrderedDict`, `Counter` and `lru_cache` ask a key for its hash less often than CPython does: only a program that counts the calls of `__hash__` sees it.

A program that uses the methods of `dict` on an `OrderedDict` (`dict.__delitem__(od, k)`, `dict.popitem(od)`, `dict.__setitem__(od, k, v)`) breaks the list of keys that CPython keeps beside the table: iterating then raises `KeyError`, gives a key that is gone or leaves out one that is there, depending on the place of the key in the table. Here only `repr` raises for a key that is gone, and the rest follows the table.

### 3.10 A bytearray changed by an argument of the method that searches it

```python
b = bytearray(b"a,b,c")
class I:
    def __index__(self): b.clear(); return 0
print(b.find(b"c", I()))
```

```text
CPython: -1, or anything: it reads memory that it gave back
here:    -1
```

`find`, `rfind`, `index`, `rindex`, `count`, `startswith` and `endswith` of CPython's `bytearray` note where the bytes are and how many before they convert their arguments (`bytearrayobject.c:1125-1199`, `bytes_methods.c`), and hold no export: when `__index__` or `__buffer__` changes the size, they search the old memory. `b[i] = x` and `b[i:j] = x` can write there, and CPython 3.12.16 may end with a segmentation fault. The other methods (`split`, `replace`, `strip`, `translate`, `join`…) convert first, then read what is there. Here all of them do. Nothing to correct: a program of `tests/conformance` must not depend on it.

### 3.11 Counts of references while a function written in C calls the object

```python
import functools, operator; from sys import getrefcount as rc
seen = []
class C:
    def __call__(self, *a): seen.append(rc(self)); return 1
    def m(self): seen.append(rc(self))
    def __index__(self): seen.append(rc(self)); return 0
    def __str__(self): seen.append(rc(self)); return ""
c = C(); list(map(c, [1])); list(filter(c, [1])); functools.partial(c)(); sorted([1], key=c); max([1], key=c); operator.methodcaller("m")(c); "%s" % c; "{}".format(c); memoryview(b"a")[c]; print(*seen)
```

```text
CPython: 4 4 4 4 5 6 4 7 4
here:    5 6 5 6 6 4 8 7 5
```

One or two more here, or less, whatever holds the object: the operations of the language themselves are right (`tests/conformance/special_methods_refs.py`, `operations_seen.py`, and `docs/runtime.md` for what adds or loses one). No program is known that decides by these.

### 3.12 The place of an error in a test that is only a name

```python
import traceback
class X:
    def __bool__(s): raise ValueError
x = X()
def f(): return 1 if x else 2
try: f()
except ValueError as e: print(traceback.format_tb(e.__traceback__.tb_next)[0].split(chr(10))[2].strip())
```

```text
CPython: ^
here:    ^^^^^^^^^^^^^^^^^^^^
```

When `__bool__` raises, a traceback marks the statement and not the name. The names of variables have no position in the tree (`E.loc`, `Code.lean`), and `evalCond` sets none: that would cost something in every loop. `f_lasti` is then the first instruction of the line that may run code. Outside of tracing, it is the call itself where CPython has moved to the last cache entry of `CALL`, once the function that runs is one of Python. Before it runs, a generator is at its `RESUME`, in CPython at its `RETURN_GENERATOR`.

### 3.13 `sys.exit` while a sub-interpreter starts

`sys.exit(4)` in a `sitecustomize` that runs for a new interpreter (`_xxsubinterpreters.create()`) ends the whole program in CPython, with status 4. Here `create` raises
`RuntimeError: interpreter creation failed`, as for the other errors of `site`, but without a word about the exit. `Capi.interpStart` in `Interpreter/Core.lean` is the place.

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

Lean's characters exclude surrogates: they stand at U+F1800 to U+F1FFF (`surrBase`, `Ops.lean`). The order at least can be corrected: `<` and `sort` compare the private characters, while `hashWide` in `Value.lean` already puts the true ones back. `"é\ud800\U0001f600".encode("punycode")` ends with an `IndexError` for that reason: `encodings/punycode.py` compares characters.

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
