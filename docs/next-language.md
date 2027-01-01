# Next work on the language

What still differs from CPython 3.12.16 in the language, the built-in types and the modules: the work list of whoever goes on with them. Speed and memory have their own page (`speed.md`).

- Each program was run on both on 25 December 2026, on the version that joins the lots on memory (`e66a31d`) and on what changes during a call. The outputs are written by a script: `python3 tests/gaps.py CPYTHON LEANPYTHON [word of a title]` runs the programs and writes them again. ` / ` stands for a new line; of a traceback only the last line is kept.
- The order: first what a real program can meet, then extensions in C, then what is short to correct, then the limits of the design.
- When a program gives CPython's output: put it in `tests/conformance/`, remove the entry here, and take the matching lines out of `README.md` ("Known limitations") and `tests/cpython/known.txt`. Add what you find.
- Files are those of `LeanPython/VM/`. Causes were read in the code unless "a guess" is said; none of the corrections below was tried unless it says so.

## 1. What a program can meet

### 1.2 A dict taken before the first weak reference

```python
import weakref
class C: pass
o = C(); o.a = 1
weakref.finalize(o, print, "finalized", o.__dict__)
del o; print("end")
```

```text
CPython: finalized {'a': 1} / end
here:    end / finalized {'a': 1}
```

An instance and its `__dict__` are one cell. `o.__dict__` gives the attributes a cell of their own when the instance already has a weak reference (`dictApart`, `Objects.lean`; `takeBack`, `Obj.lean`; `tests/conformance/weakref_vars.py`); so does an object that a weak reference gave back, and one that is being finalized. A dict taken before stays the cell of the instance, and a weak reference made later lives as long as it. `__del__` runs at the right time. Doing it at every `__dict__` was tried: this program is then right, but reading an attribute while a program holds the dict takes 1,455 instructions in place of 494, and `o.__dict__["a"] = i; o.a` 4,247 in place of 2,552.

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

### 1.4 Finalizers: in what order

```python
class A:
    def __init__(self, n): self.n = n
    def __del__(self): print(self.n, end=" ")
len({1: A("a"), 2: A("b")}); print("temporary")
```

```text
CPython: a b temporary
here:    b a temporary
```

Lean frees an array from its end. Where a program lets a value go, `endOf` (`Release.lean`) takes it apart in CPython's order: ends of frames (`dropFramePrim`), variables and attributes that get another value or are deleted (`slotSetPrim`, `putAtPrim`, `dropStr`), exceptions whose handler ends, objects that were finalized (`runPending`). 6,000 values and calls drawn at random end as in CPython (`tests/conformance/finalizer_order_containers.py 0 6000`; 4,345 differed before). The same for items that lists, dicts and sets lose, results that nobody takes and what generators handled (`finalizer_order_taken.py 0 6000`; 3,452 differed before): these places ask `orderly` and call `letEnd` instead of writing over the old value. What remains: the arguments of a call of a built-in function, which Lean lets go somewhere in that function; what is more than 100 levels deep; what stands twice in the same container.

A generator that ignores `GeneratorExit` keeps its stack and the exception until the next collection, as in CPython (`tests/conformance/generators_ignoring_exit.py`). Of the programs of `generators_random_exceptions.py`, 6 of 6,000 (`0 6000`) and 2 of 3,000 (`20000 23000`) still differ:

- 1054, 1542, 4031: a generator dropped by the loop that goes through it, when the generator that holds the loop is dropped too. What `sys.unraisablehook` is told names the frame that dropped the outer one, not the outer one itself. Each loop over a generator would have to say whose it is, a price for all.
- 4921: `break` in a handler; the iterator ends at the next line here, at that of `break` in CPython.
- 1133: two generators that wait for each other, ended by an exception raised in a handler: their variables end in another order.
- 3986: the exception given to `sys.unraisablehook` has another traceback.

What it costs: nothing is looked at before the program has an instance with `__del__` or a weak reference with a callback. From then on each container that ends is read once (`hides`, in Lean: written in C it cost 1.6 % less for `product`, the same for the others). Many modules of the library make such a reference, so most of the 64 programs of `tests/speed` pay it: 4.3 % for `product` (8,000 tuples that go one by one), 2.2 % for `difflib`, 1.4 % or less for the others.

### 1.5 How many times `__eq__` of a key is called

```python
class K:
    calls = 0
    def __init__(self, name): self.h = hash(name)
    def __hash__(self): return self.h
    def __eq__(self, other): K.calls += 1; return False
class C: pass
o = C(); o.__dict__[K("n")] = 1; getattr(o, "n", 0); a, K.calls = K.calls, 0
try: o.n
except AttributeError: pass
b, K.calls = K.calls, 0
d = {"n": 1, K("n"): 2}; K.calls = 0; dict(d)
print(a, b, K.calls)
```

```text
CPython: 1 1 1
here:    1 2 0
```

Only a key that must be asked can tell: one that is not a text, or of a subclass of `str` with its own `__eq__`, with the very hash of the name looked up. Results are the same: 1,080 programs give those of CPython, 76 another count. By cause:

- one search too many here: a name that a module or an instance does not have (`getattr?` and `fetch` ask, then `objAttr` again, `Obj.lean`); `C.n = 7` and `del C.n` (`clsSetattr` reads the old value first);
- a class with such a key is searched at each look; CPython keeps the answer in its cache of types, indexed by the address of the name;
- the copy of a dict into an empty one (`dict(d)`, `{**d}`, `f(**d)`): CPython clones the table when it has the smallest size or is half full, else inserts one by one and compares; here the copy never compares. It needs the size that CPython's table would have, which depends on the order of insertion;
- at the level of a module CPython searches the locals, then the globals, the same dict; here once;
- CPython's probe can come back to a place before it finds an empty one, and asks the key there again; here a place is met once.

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

### 1.7 A name that stands twice in a dict, after `del S.__eq__`

```python
class S(str):
    __hash__ = str.__hash__
    def __eq__(self, other): return False

d = {S("__name__"): "odd"}
d["__name__"] = "plain"
del S.__eq__
exec("def f(): pass", d)
print(d["__name__"], d["f"].__module__)
```

```text
CPython: odd odd
here:    odd plain
```

`__eq__` said that the two keys differ, then says no more so. CPython finds the first of them. Here the general search does too, but a name that the interpreter itself looks for (`getStr?`, `setStr`) goes by `findStrU`, which tries first the place where a dict had this name last: the text behind.
Two calls may give two places (`docs/kernel.md`, "What a function without an action promises"); no theorem speaks of such a key. To let `findOddPrim` answer `unsure` for a key of a subclass whose text is equal would give one place, still not CPython's, and slow down the dicts that have such keys.

### 1.8 A `__getattribute__` written in the dict of `type`

```python
import ctypes, gc
seen = []
old = type.__dict__["__getattribute__"]
def asked(c, n):
    seen.append(n)
    return old(c, n)
names = [x for x in gc.get_referents(type.__dict__) if type(x) is dict][0]
names["__getattribute__"] = asked
ctypes.pythonapi.PyType_Modified(ctypes.py_object(type))
list[int]
print("__class_getitem__" in seen)
```

```text
CPython: False
here:    True
```

`PyType_Modified` reads the special methods again in the dict of the class, for `type` too (`Capi/TypeApi.lean`); CPython only forgets what it had looked up, and the slots stay as they were. Accepted: no program does this by an assignment.

### 1.9 A `super` object that exists is not changed

```python
class A: x = "A"
class B(A): x = "B"
class C(B): pass
class D(B): pass
o = C(); s = super(B, o); o.__class__ = D
super.__init__(s, B, o)
print(s.__self_class__.__name__)
```

```text
CPython: D
here:    NotImplementedError: a super object that exists cannot take another class or object, nor its object with another __class__
```

`Value.super` is a value, so `super.__init__` on an object that is made already cannot give it other fields; it refuses. An instance of a subclass of `super`, or one for which `super.__new__` found no class to look by (`super.__new__(super)`, `super(B)`, `super(int, 3)`, whose class `__init__` finds), has a cell and takes them. Smaller differences of the same kind:
`super.__new__(super, A, o)` is filled at once where CPython waits for `__init__`; `super(B).__get__(None)` gives the object, not a `TypeError`; `gc.get_referrers(o)` does not find a `super` object.
CPython asks `__class__` twice where the instruction `super().name` is specialized and the name is not found (`_PySuper_Lookup`, then a second `super`): once here.
Of `super().x` without argument: where the first argument was deleted, CPython has `UnboundLocalError`, here `RuntimeError: super(): arg[0] deleted`, but CPython's error where the code is traced or monitored; where the cell `__class__` is still empty, `NameError` there, `RuntimeError: super(): empty __class__ cell` here. A code object whose number of arguments is changed by hand (`code.replace(co_argcount=0, co_kwonlyargcount=1)`) keeps the first argument that `super()` had when it was compiled; CPython raises `RuntimeError: super(): no arguments`.

## 2. Extensions in C

| Subject | What happens | Where |
|---|---|---|
| `pyexpat.expat_CAPI` | absent (1.6) | `Lib/Expat.lean` |
| A class that C code has seen | never ends (3 KB each) | `Capi/Type.lean` |
| Order of the finalizers, where CPython has another one; nothing is lost, and each end is that of its statement | (1) `T.m(*[a])` for a bound method, `o(a)` for a `__call__` in Python: the variables of the function end before the argument there, after it here. (2) An object among the arguments of an exception that C code drops: before the traceback there, after it here. (3) The arguments of a function of an extension, called without a star: `f(a, b)` ends `a` first there, `b` here. (4) At the end of a program an object that only a built-in iterator, `partial`, `property` or generator of the main module holds: the globals are `None` already when its `__del__` runs, and `AttributeError` is shown | (1) `callV`, `Eval.lean`; (2) `mirrorFree`, `Capi/Core.lean`; (3) `callDef`, `Capi/Module.lean`; (4) not looked for |
| `greenlet`: `test_untracked_memory_doesnt_increase_unfinished_thread_dealloc_in_main` | a stack that greenlet throws away, its thread being over, has the one reference to the `Frame` of the function that waits: about 0.6 KB for each such greenlet, 62 passes of 100 fail (`tests/packages/PACKAGES.md`). The same kind of loss as in the next line. No sound way is known: Lean does not say what a stack holds | `dropStack`, `Capi/Core.lean` |
| `greenlet`: `test_issue251_issue252_need_to_collect_in_background` | when a thread ends, greenlet drops the one reference that an abandoned stack still has on the main greenlet. Two are there: the one that all of Lean shares and that of the call. With one alone greenlet gives back Lean's: tried on 27 December, signal 11 in `test_kwarg_refs`. Price: a reference of C for each one of Lean, in every call. What it costs now: one greenlet for each such thread | `withSelf`, `Capi/Descr.lean` |
| `gevent`: `test_sendall_timeout` | 0.30 s where the test allows 0.21 (0.45 before `widePages`): the 500 MB of `bytes` given to C are copied. Price: `bytes` of Lean laid out as those of C, that is another type than `ByteArray` | `mirror`, `Capi/Core.lean` |
| `id()` of a class is not the address of its type, `id()` of a text or number no address at all | `ctypes` code that writes the slots of a built-in type ends the process (`forbiddenfruit`: `curse(int, "__add__", f)`) | `Capi/Type.lean`; the branch `stay` changes the first |
| Version tags of dicts and types, `PyUnstable_GC_VisitObjects`, writing into a tuple that the program holds | absent, or not as in CPython | one line for each in `tests/cpython/known.txt` |

`docs/c-api.md`, "Not done", has the causes and the order.

## 3. Short corrections

### 3.1 Attributes and types

```python
import sqlite3
print("enable_load_extension:", hasattr(sqlite3.Connection, "enable_load_extension"))
```

```text
CPython: enable_load_extension: False
here:    enable_load_extension: True
```

CPython has it only when built with `--enable-loadable-sqlite-extensions`, as distributions do: keep it.

### 3.2 Members that a class has here and not in CPython, or the contrary

```python
import _thread, functools
print("__dict__" in vars(_thread._local), "__vectorcalloffset__" in vars(functools.partial))
```

```text
CPython: False True
here:    True False
```

What is left of a comparison of `vars` of the 996 classes that both have: `_thread._local.__dict__`; `__vectorcalloffset__` of `functools.partial`, `operator.attrgetter` and `operator.itemgetter`, which reads a pointer of C in the instance and has no meaning here; `__release_buffer__` of `_buffer_wrapper`, which no program gets; the two methods of 3.1. How the rest is done: `Lib/Vars.lean` for what the slots of C put in a dict, or not (`tests/conformance/class_dicts.py`, `class_slots.py`); `regNoNew`, `regMaker` and `regEnd` (`Obj.lean`) for `tp_new` and `tp_dealloc`, which are no `__new__` and no `__del__` (`builtin_new.py`).

### 3.7 `gc.get_referents`: what is not known here

```python
import gc
class A: pass
a = A(); a.x = 1; a.__dict__
def g(): yield
print(gc.get_referents(a)[0], [type(x).__name__ for x in gc.get_referents(g())])
```

```text
CPython: {'x': 1} ['str', 'str', 'function', 'code']
here:    1 ['str', 'str', 'code']
```

It follows `tp_traverse` (`visits`, `Lib/Sysmods.lean`; `tests/conformance/gc_referents.py`, `gc_referents_library.py`), but for the `__dict__` of an instance once it was asked for, the function of a generator, and what stands in the state in Lean of `lru_cache`, `cmp_to_key`, `methodcaller`, `tee`, the iterators of `deque`, `io` and `memoryview`. `gc.get_referrers` says which object holds the value here: a function for its defaults, where CPython names the tuple.

### 3.8 Texts of errors

`python3 tests/arguments/compare.py CPYTHON LEANPYTHON` calls every function and method of the modules in C with 0 to 6 plain objects and with a keyword, and prints what the two answer differently, by kind: 575 calls of 27,426, in 10 seconds. How each function counts its arguments, where it is not the usual way, is in `argForms` (`Obj.lean`). What is left, the most frequent first:

- which check comes first, on an object that is closed or of an abstract class of `io` and `mmap`: `m.write()` says that the map is closed, not that an argument is missing;
- names that CPython gives to a constructor in C and not to the class: `sha3_224()` for each of `sha3_*` and `shake_*`, `make_encoder()`, `lru_cache()`, `teedataobject`;
- "an integer is required" where C does not ask for `__index__`: `__setstate__` of iterators, `os.major`, `os.minor`, `os.makedev`;
- a path that is refused: "expected str, bytes or os.PathLike object" or "open: path should be string, bytes or os.PathLike", function by function.

A method of a method, more than 100 deep: the error names the class `method`, not that of the function at the end (`getattr.go`, `Obj.lean`, stops there).

```python
import types
f = "abc".upper
for _ in range(101): f = types.MethodType(f, 1)
try: f.no_such
except AttributeError as e: print(e)
```

```text
CPython: 'builtin_function_or_method' object has no attribute 'no_such'
here:    'method' object has no attribute 'no_such'
```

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

`from m import *` where an item of `m.__all__` is an instance of a subclass of `str`: CPython stores the name under that object, `starNames` (`Eval.lean`) under its text; seen by who looks at the type of the key, or at `e.name` of the error for a name that is missing.

A module that takes itself out of `sys.modules` (`del sys.modules[__name__]`): in CPython `import m` ends by `KeyError: 'm'`, from `_load_unlocked`; here it succeeds, as long as `importlib` has not started (the last line of `importModule`, `Eval.lean`).

`sys.modules["time"] = None`, then `import importlib.util`: CPython has `time`, `marshal`, `_warnings`, `posix` and `_weakref` loaded before the program starts, and succeeds; here `importlib` starts after that line, asks for them and fails.

`print(a, b)` takes the text of every argument before it writes the first; CPython writes `a` before it asks `b` for its text, which shows when `b.__str__` prints or raises.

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
here:    5 6 5 6 6 4 8 8 5
```

One or two more here, or less, whatever holds the object: the operations of the language themselves are right (`tests/conformance/special_methods_refs.py`, `operations_seen.py`, and `docs/runtime.md` for what adds or loses one). No program is known that decides by these.

### 3.12 `f_lasti` outside of tracing

It is the first instruction of the line that may run code, or the call itself where CPython has moved to the last cache entry of `CALL`, once the function that runs is one of Python. Before it runs, a generator is at its `RESUME`, in CPython at its `RETURN_GENERATOR`.

### 3.13 `sys.exit` while a sub-interpreter starts

Done: the program ends with that status (`tests/conformance/interp_exit.py`).

### Syntax errors

Of 78,000 programs of the library broken at random, 3 have another error here than in CPython. The known forms:

- a quote inside the braces of an f-string, where CPython goes on to read the rest of the line: `f"{a!r:")`, `f'{a:{b}`, `f'''{a:x⏎b'''`, `f'{x' str(y), main='p.m:fn')`;
- a bracket that is not closed before a string, a few lines further: "Perhaps you forgot a comma?" here, "'(' was never closed" in CPython;
- mode `single`, a decorator alone in a block at the end of a source without a newline: the column is one more here.

A `finally` that a `return`, `break` or `continue` goes through is compiled once more by CPython for each: with the filter `always`, a `SyntaxWarning` in it is given that many times more.

### What `gc.collect` counts

`tests/final/counted.py` shows it for one cycle of each kind. Left: `gc.garbage` has neither the cell and the tuple of a function (they are counted) nor the dict, tuples and descriptors of a class (counted);
a list iterator in its own list and a slot wrapper bound to an object are not counted; a suspended generator that holds itself is collected here, not in CPython.

### `__loader__` while a module is being imported

`dict(globals())["__loader__"]`, `globals().items()` in the body of a module that is imported give `None` until the name is read (`__loader__`), where CPython gives the loader. After the import, and in a script, with `-c` or `-m`, both are the same.

### `_testcapi.type_get_version`

It reads `tp_version_tag` from memory: 0 here until something asks for a version (`type_assign_version`), where CPython gives one at the first read of an attribute. To do the same, each search in a class
would have to look whether C code sees the class and give it its version: too much for the most frequent operation, for a number that only CPython's `test_type_cache` reads.

## 4. Limits of the design

Correct one only if a program needs it.

### 4.1 Private characters in place of surrogates

Done: [texts.md](texts.md). A text that uses all 29 blocks of private characters that a method of `str` could borrow raises `NotImplementedError`, if it also has a character of U+10F000 to U+10F800.

### 4.2 Collector, sizes, loader

```python
import gc, sys
class C: pass
gc.collect(); a = C(); a.a = a; gc.collect(1); gc.collect(1); del a
print("collect(0):", gc.collect(0), "id() used again:", len({id(object()) for _ in range(100)}) < 5)
print("sizes:", sys.getsizeof(C), sys.getsizeof([1, 2, 3]), sys.getsizeof(vars(C())), sys.getsizeof(type))
print("frozen:", __import__("_imp").is_frozen("os"), type(__import__("json").__spec__.loader).__name__)
```

```text
CPython: collect(0): 0 id() used again: True / sizes: 1704 88 288 432 / frozen: True SourceFileLoader
here:    collect(0): 1 id() used again: False / sizes: 1704 80 64 432 / frozen: True SourceFileLoader
```

The collector has no generations: `gc.collect(0)` finds all the garbage. The memory of an object that ended is not given at once to the next one. The library is in the binary, with a finder of its own. All of this is in the README.

The sizes that remain follow no rule that could be written without the history of the object: a list has in advance what CPython's way of growing it gave (88 bytes for `[1, 2, 3]`, 80 for `[a, b, c]`), a `__dict__` the room that the other instances of the class made for the shared keys. They are not copied for the tests that ask them (`test_dict.test_splittable`, `test_sys.test_objecttypes`).

On macOS the runtime of Lean opens descriptors of its own before the program; on Linux the first file opened is number 3, but not in a program that embeds `libpython3.12` (Lean's shared runtime starts them itself).

A program that closes all its descriptors to become a daemon (`os.closerange(3, 1024)`) works: threads, `subprocess`, `asyncio`, signals and imports were tried after it.

### 4.3 `tracemalloc` and `perf`

```python
import sys
try: sys.activate_stack_trampoline("perf"); print(sys.is_stack_trampoline_active())
except ValueError as e: print("ValueError", e)
```

```text
CPython: True
here:    ValueError perf trampoline not available
```

The lines that `tracemalloc` gives within a statement are those of CPython for operations and calls (`tests/conformance/tracemalloc_statements.py`), not for each display. `perf` would need code of the machine made for each function, which a tree has not.

### 4.4 Others, without a program here

- A function that already runs when `sys.settrace` is called by another function gets no `opcode` event (`test_sys_settrace`, `test_09`): `docs/language.md`, point 1.
- Interpreters of one process share one lock: they never run Python code at the same time, also when they ask for their own (`Lib/Thread.lean`, `Lib/Interps.lean`).
- `nis`, `_testcapi`, `_testinternalcapi` in part and `_xxtestfuzz` are absent.
- The parts of a cycle are emptied in another order, and a weak reference that a finalizer makes to one of them is dead once they are emptied: CPython may still give the object, half cleared (`test_gc`, `test_function_tp_clear`, a function without a name). To give it, every kind of object would need a state "emptied" that all its users expect.
- `Unpickler.memo = {…}` keeps the values given; CPython 3.12 loses them, and may crash at the next `load`. Ours is right on purpose.

- `decimal` with a precision of a billion digits (`MAX_PREC`; the last question of the FAQ of `library/decimal.rst`): the number is an integer of Lean, whose
  digits take several times the 500 MB of CPython's, and the process ends for lack of memory.
- The names of a module in C stand in another order in its `vars` (`dir` sorts them): only `builtins` has CPython's, for the names proposed after a `NameError`.
- `socket.sendall` with a timeout through an extension (gevent's `test_sendall_timeout`, 0.21 s asked, 0.30 here): `bytes` given to C code are copied to a block of C. The same for each big `bytes` that C code reads.
- An error in a source given as bytes to `eval`, or for a single statement, shows its line with an end of line that CPython leaves out; bytes that are wrong and indented give `IndentationError` in CPython.
- A `super` made for an instance or a class (`super(A, x)`, `super()`) keeps them: `__init__` called on it again with others raises `NotImplementedError`. One made for another value, or of a subclass, takes them as in CPython.
- `hashlib.new` knows the hashes that CPython lists and all their names in OpenSSL 3, not the two others that OpenSSL answers to (`null`, `KECCAK-KMAC-128`).

- `classes_random.py`: 2 of 3,000 programs (`0 3000`) and 6 of 2,500 (`20000 22500`) differ, all in `__subclasses__()` after a class whose creation failed: the class goes at the next collection in both, and collections do not come at the same moment.

## 5. No longer different

Named in older lists; a program for each gave the same on both on 24 December 2026: `line_iterator` and `positions_iterator` that can be made, `_ssl._SSLContext` with an unknown keyword, `opcode` events in a function that names `settrace`.

## How to look for more

1. The failures of the measure: `tests/final/results/`, and the reasons `limit` of `tests/cpython/known.txt`, one by one.
2. The same program on both, for every function and method of a module: names, `vars` of classes, signatures, wrong numbers and types of arguments, empty and huge values. CPython 3.12.16 comes from `tests/final/setup.sh python`.
3. The suites of packages (`tests/packages/`): a difference there is one that a user meets. Those in pure Python: `tests/packages/pure/`.
4. The examples of CPython's documentation, 8,000: `python3 tests/documentation.py CPYTHON LEANPYTHON DOC [page ...]`. What is left besides times, identities and
   random names: `ctypes` (`_frozen`), `howto/isolating-extensions` (a module in C imported again keeps its classes), the end of `library/faulthandler` (CPython
   crashes there too) and the recipes of `library/itertools` that count to 30 millions, in more than 10 s.
5. Each program of `tests/conformance` imported as a module, twice, with `LEANPYTHON_CACHE=`: the second time it comes from its `.pyc` and runs as bytecode (`Bytecode/Run.lean`), another way than the first. `tests/conformance/pyc_same.py` has what differed.
