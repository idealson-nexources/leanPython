# CPython's C API

Extension modules compiled with CPython 3.12's own headers (or taken from PyPI) are loaded by this interpreter: the executable exports the functions of
the C API, written in Lean, and objects have the memory layout that the macros and inline functions of the headers expect.

## Design
Two kinds of blocks behind a `PyObject*`; `ob_refcnt` counts C's references only (nothing of ours in it), both kinds.
1. **Mirror**: made for a Lean value (built-in types, functions, modules, instances of Python classes without a C base). It owns 1 Lean reference to
   its value. At `ob_refcnt` 0, `tp_dealloc` gives it back and frees the block. A later crossing may make another block: nobody in C knows the old one.
   Value -> mirror: table `key -> address`, both plain words, line removed when the mirror dies. key = address of the cell (`U`) of mutable things,
   of the String/ByteArray/Array itself for str, bytes, tuple. Ints and floats: no key, a new block each time; None, True, False, Ellipsis,
   NotImplemented, ints -5..256: fixed and immortal.
   Word 0 = made by C and not read yet (PyTuple_New, PyList_New, PyBytes_FromStringAndSize(NULL), PyUnicode_New): the value is read at the first `fromC`.
   So are a bound function of C and an `AttributeError` that the short ways of `Direct.lean` make (`readBound`, `rawFields`): most end without a value.
2. **Native**: instance of a type with C code in its bases. The block is the object. Lean sees `.obj cls attrs (.owned g payload)` where `g` is a `CRef`:
   an external object that owns 1 in `ob_refcnt` and one reference to `attrs`. A proxy can die and be made again: while one lives, the table
   `address -> CRef` gives the same `attrs`, so `is` and `id` hold. Release: at once if ob_refcnt > 1, else put off to the next safe point
   (`attention`, as for `__del__`): C code never runs inside a `lean_dec`.
   State lives on the C side: `payload` (C subclass of dict, int, tuple...: the built-in value) in the prefix; `attrs` = the dict at `tp_dictoffset`
   (mirror sharing the same `U`), or the prefix for classes made by Lean (`__slots__`), or an empty one.
3. **Types**: `.cls r` <-> PyTypeObject. The Lean word (owned `.cls`) stands in `tp_cache` (unused by 3.12) for every type: static symbol, block of ours,
   or static type of a .so; so no prefix is needed. Class -> type: the same table, key = address of `r`. Built-in and C types stay for ever; that of a class written in Python
   (`fOurs`) is counted: its class holds it (`cref`), it holds its class, and the collector ends both (`endType`).
Prefix, 48 bytes before EVERY block that we allocate (mirrors, tp_alloc, PyObject_Malloc/New, PyObject_GC_New; not PyMem_*), so that free is uniform:
   -48 next, -40 prev (collector's list), -32 Lean word (value of a mirror, payload of a native), -24 key, -16 work word of the collector, -8 extra
   (list: the Array last seen; native of a Lean class: its attrs `U`). Static objects of a .so have none: read it only if the type says so.
What a type says about its instances, in bits of `tp_flags` that CPython leaves free (never inherited by PyType_Ready):
   40 mirrors; 41 natives with a payload in the prefix; 42 natives with their `attrs` in the prefix.
Borrowed references (PyDict_GetItem, PyDict_Next...): the mirror of the container keeps the mirrors it lent (`lend container item`); PyList/PyTuple items are in ob_item.
Lists: mirror keeps a reference to the `Array` it was filled from, so any change made by Lean copies the array and shows by its address (O(1));
   changes by C (PyList_SET_ITEM) show by comparing ob_item with the last copy. `allocated` is the room of `ob_item`,
   which moves only as in `list_resize`: C may keep its address as long as the size does not change (`listOut`, `tests/capi/kept.c`).
Errors: `current_exception` of a real PyThreadState block is the truth while C runs.
Exported Lean functions: `@[export PyX] def ... : BaseIO USize := api 0 do ...` : a Lean exception becomes the current one and the result NULL.
Addresses of our own symbols: `sym? "PyLong_Type"`: the executable exports `Py*` and `_Py*` (link option), so internal functions are called `PyLean_*`.
Nothing is done before the first load of a .so (`start`).
## Questions and answers
- **When a mirror dies**: at the `Py_DECREF` that brings ob_refcnt to 0, in `_Py_Dealloc`, at once; that of a text, bytes, tuple or list that Lean still
  has elsewhere waits in `pool` for the return of the running C call, since C may still use what is inside: tp_dealloc removes
  the line of the table, gives back the C references of its items (tuple, list, lent ones), its Lean word, and frees the block. If the Lean value dies
  with it, `__del__` waits for the next safe point as usual. A new mirror starts at 1, owned by the caller of `toC`.
- **A block that sleeps**: the block of an object with a cell stays at its address when C gives its last reference back and Lean still has the object
  (`asleep`): it has nothing but its type, and wakes up when C gets the object again. Nothing tells the end of the object. Its block is freed when another
  value takes its key (`mirrorSet`, the one function that writes a mirror into the table: what is overwritten there by another way is lost for good), or by
  `sweepSleepers`: at a full collection, at another one when a quarter of them are new, or when there are twice as many as the last time. `LEANPYTHON_GCCHECK=1` stops when those counted (`numAsleep`) are not
  those of the table; `tests/capi/test_leak.py` looks at the memory in use for all containers and values, given up by C, by Python and by a collection.
- **How a value finds its mirror**: one open-addressing table in static C memory (no Lean object in it), looked up by key at a `toC` only. Without extension nobody
  calls `toC`: no test, no field, no cost. Two functions hide it (`mirrorGet`, `mirrorSet`), so that a flag bit or a third word of `U` can come later.
- **Who keeps a borrowed reference alive**: PyTuple_GET_ITEM / PyList_GET_ITEM: `ob_item`, whose pointers are owned by the mirror of the container, made when the mirror
  is made. PyDict_GetItem*, PyDict_Next, PyModule_GetDict, PyImport_AddModule, PySys_GetObject: `lend container item`: the mirror of the container owns the mirror
  lent, keyed by the key of the item (a second loan of the same key replaces the first; PyDict_SetItem/DelItem by C drop it); all go with the container's mirror.
  When the loans of one container pass a bound that doubles, those whose value is no longer in the container are dropped. PyErr_Occurred: the thread state.
- **What C may keep without a reference**, as in CPython, as long as the object lives. An object with a cell (`hasCell`): its block *sleeps* when C gives its last
  reference back (`sleepBit`): same address, empty, no reference; it wakes up when C gets the object again, or uses the address (`rouse`). What nothing tells to be
  over is looked for when 20000 of them sleep (`sweepSleepers`). Functions and descriptors sleep with their fields (`staysFull`), which dispatchers read without a
  function of the API: `m_self` is not owned if its own block stays (`staysAt`). Code objects and functions in Python keep their texts (`codeRest`, `funcRest`),
  for speed only: C code that calls functions gives them back each time. Objects of C (capsules, instances of C types) and types: the block is the object. The capsules that Lean made (`_ucnhash_CAPI`…) have a value and a key, but end in the `tp_dealloc` of C:
  `blockFree` takes the key of any block out of the table, whoever frees it, and `beforeMove` forgets the value of one that C gives another size.
  What was borrowed from a module of Lean (`PyModule_GetDict`, `PyDict_GetItemString`): the block of the module stays with what it lent while `sys.modules` has it
  (`keptMods`). Not kept: texts, bytes, tuples and numbers that C got in another way, except those whose address it made a number (`told`).
- **`id()`** of a class, of `None` and of the other constants is the address of its block, for programs that give it to C as a number (numba): that of the symbol, or a
  place reserved at the first question (`classPlace`), filled when the class crosses, or when C passes that address. The place has the size that
  `typeC` will ask (a metaclass written in C has more fields, and so have those made from it): the number never changes while the class lives. It is another number than `hash() << 4`. For other
  objects `id()` is the address of the cell, or that of the block of an object of C.
- **`__slots__`**: behind the block of a class written in Python stand the `PyMemberDef` of the slots that it adds, `Py_SIZE(type)` of them, at the `tp_basicsize` of its
  metaclass, as in CPython (`typeC`, `membersSize`). An instance that is a block of C (`inC`: its base is a type of C, or its metaclass is) has their values at these offsets and nowhere
  else (`nativeSlot`); `subtype_traverse`, `_clear` and `_dealloc` go through them (`eachSlot`). An instance that Lean has shows them in its block from the moment when C asks for its
  dictionary (`slotsOut`, in `PyObject_GenericGetDict`), not before: C code that reads the offsets without that sees NULL. It always does in an instance of a subclass of `dict`.
- **A metaclass written in C** may hold more in its classes: `fillNodes` calls its own `tp_traverse` for the node of a class, `unlinkMirror` its own `tp_clear`; its `tp_call`,
  `tp_new` and `tp_init` are called, and an exception that they leave behind is raised where CPython finds it. `tests/capi/slots.c`, `meta.c`.
- **A `Py_buffer` that C code changes**: a memoryview made for C code is looked at again when that code returns (`viewsNew`, `viewsHook`), and shows what its `Py_buffer` says then; later
  changes are not seen. A buffer may be given back through another `Py_buffer`, with `obj` and `buf` alone: its owner is told at once, and its block goes when as many were given back
  (`lenders`, `lostLoan`).
- **Objects that C code changes after they were made** (`tests/capi/anew.c`): `fromC` compares the block with the value that it is bound to, and reads it again if they differ. An `int`: sign and
  digits (`renumbered`). `float` and `complex`: the numbers. A tuple: its
  items. Texts and bytes: only those whose block C code asked for to fill it or that it copied (`PyBytes_FromStringAndSize`, `PyUnicode_New`, `_PyUnicode_Copy`, the `Resize` functions). **Not
  seen**: C code that writes into the text or bytes that another function gave (`PyBytes_FromFormat`, `PyBytes_FromObject`, `PyUnicode_Substring`, `PyUnicode_Concat`…), which CPython's documentation
  forbids, but which changes the object there.
- **Memory that the system refuses**: a function that takes a size from C code asks for the block with `newBlockC` or `callocC` and returns NULL with `MemoryError`; from 2 MB on it may be refused.
  What the interpreter needs for itself comes from `calloc`, never 0: when `malloc` has no more it takes from Lean's allocator, which gets what is kept aside (`strayCalloc`);
  `cfree`, `crealloc` and `roomOf` then ask whose the memory is (`strays`). `tryCalloc` and `blockAlloc` may give 0: look at it.
- **The bytecode of a function** is not made because it goes to C: `fillCode` counts the variables and gives the names without it, and `rawKnown` puts the names in its order once it is made.
- **When a list is synchronised**, for lists that have a live mirror only (chained together):
  C -> Lean (ob_item compared with the last copy, then written into the cell): on entering an exported function that can run arbitrary code or read any object
  (`api`), and when a C function called by Lean returns (`callC`). Exported functions that touch no container (`leaf`: PyLong_FromLong, PyErr_Occurred...) skip it.
  Lean -> C (Array address compared with the one held, then ob_item rewritten): on leaving `api`, and just before Lean calls C.

- **`id()` of a `mappingproxy`** is the address of its mirror, kept in `proxies` until the program has dropped the view: `mapping` (offset 16) leads to the dict of the class
  itself. `handOut` notes the dicts of built-in classes given so, whose contents `swapPatched` exchanges between interpreters.

## Known limits
- An `int` out of -5..256 or a `float` has no identity in Lean: crossing twice gives two addresses for one object. Read twice from the same container
  (`ob_item`, or a loan of `lend`) it keeps one address while the container's mirror lives.
- An item that Python takes out of a list whose block C has ends when C runs next, not at once: the block still has a reference to it (`listOut`), and its `__del__` waits.
- **Objects without a prefix** (`Guest`, in `Core.lean`): of a built-in type, in memory that `PyObject_Malloc` did not give. The words before them are neither read nor written; a table has
  them by address, with the value first read, which stays the same object as long as the fields do not change. They are found where a library is loaded (`findStatics`: its data that may be
  written has a count of `PyObject_HEAD_INIT` and the address of a built-in type) and in `PyObject_Init`, `PyObject_InitVar` (static data, or an address that `malloc` gave). `fromC` asks `apart`, the
  one comparison that `_PyRuntime` needed already. What remains:
  - only `float`, `int`, `complex`, `bytes`, `str` and `tuple` are read; another type (a static `list`) raises `NotImplementedError`, or is taken as ours when zeros stand before it;
  - not found: a type written by hand in the head (`Py_SET_TYPE`), static objects of a library that the module is linked with, and with an allocator other than that of glibc or macOS
    a block with 0 before it. These are read as ours still, with a wrong value if the 48 bytes before them are not 0;
  - an instance of a subclass of a built-in type in such memory; the block of `malloc` is immortal, unless C code calls `PyObject_Free` for it;
  - what C code gets back for such a value is another block than its own.
  None of 1,418 native modules of PyPI and of CPython that we had has such a static object. `tests/capi/guest.c`.
- The type of a built-in class (`types.txt`, `fill`) has what CPython 3.12 has in the fields that headers read without a test: names, sizes, `ht_name`, `ht_qualname`, `ht_module` and the five
  structures of a heap type, and the same functions present or absent; `tests/capi/typefields.c` compares them for all classes. What differs: `tp_methods`, `tp_members`, `tp_getset` and `tp_doc` are NULL
  (`tp_dict` and `__doc__` have it all), `tp_dict` is there also for the static types of an interpreter, whose field is NULL in CPython, `tp_dictoffset` and `tp_weaklistoffset` are 0 for a class whose block does not hold them,
  `tp_subclasses` and `tp_weaklist` are NULL, `tp_cache` is ours, `ht_cached_keys` is NULL for `TypeVar` and its like too (no header reads it), `tp_vectorcall`, `am_send` and `tp_is_gc` are NULL (`PyObject_Vectorcall`, `PyIter_Send` and `PyObject_IS_GC` do without them),
  and `tp_clear` stands wherever the collector looks. Exceptions that CPython makes with `PyErr_NewException` keep their attributes as those of a `class` statement do (`Py_TPFLAGS_MANAGED_DICT`).
- `func_annotations` is always the dict: in CPython it is the tuple that the compiler made until somebody asks for the annotations.
- Keys of the table: the address of the cell; + 2 for a module, + 4 for an instance, which share their cell with their `__dict__`.
- A class that crossed has a block of 3 KB as long as it lives; asking its `id()` does not make it cross. Types made by C code stay for ever.
- `_PyRuntime` (`tools/capi_data.py` measures its offsets with the internal headers; its locks have another size on each system, table `LOCKED`) is a block of zeros where `fillRuntime` writes what CPython has
  there at its start: small ints, bytes of one character, the texts of `_Py_ID` and `_Py_STR`, the empty tuple, `parser.dummy_name`, `preconfig` (`writePre`), the first
  interpreter and thread. These objects touch each other: no prefix can stand before them, so `fromC` knows them by their address (`inRuntime`) and reads them each time.
  They never cross the other way: a text equal to `_Py_ID(x)`, interned or not, has another address. A new field that C code wants: give it here, or it reads zero.
- The state of an interpreter is a block of zeros too (`interpRoom`), larger than a `PyInterpreterState`: we read nothing there. `Python-ast.c` compiled into a module makes its
  classes in the field `ast`; they stay for ever. `Pegen.lean` has the functions that CPython's parser asks for; `tests/capi/pegen.c`.
- `Internal.lean` has the private functions that `_testinternalcapi` asks for (`_Py_hashtable_*`, `_Py_normpath`, `_Py_EncodeLocaleEx`, `_PyEval_AddPendingCall`,
  `_PyCompile_*`…); `tests/capi/internal.c`. Of what CPython's test modules use, only `_Py_Get_Getpath_CodeObject` stays absent
  (`getpath` is no frozen code here).
- Every function that a public header of CPython declares for Linux is there; `tests/capi/rest.c` calls those that few modules use. The `_Py*` that nobody asked for are
  absent, about 130 in public headers: a module that needs one does not load, and the message names it.
- `Frozen.lean`: the tables `_PyImport_FrozenBootstrap`, `…Stdlib`, `…Test`, from the list `frozen` of `Lib/Marshal.lean`. `code` is NULL and `size` 0, as CPython allows for
  what is only "deepfrozen": `get_code` makes the code from the text in the binary.
- A module made by C code stays for ever: its block holds `md_def` and `md_state`.
- `_PyX` cannot be the name of an `@[export]`: the Lean function is exported as `PyLean_PyX` and `underscored` makes the symbol lead to it.
- A C call that does not return, such as the loop of gevent's hub: what C released and that waits in `pool` (`poolKeep`, lowest bit set) is looked at when 16
  have come, then when they are twice as many as were left; what nothing else has any more goes at the next safe point (`poolSweep`), since in CPython it would
  have ended by then. In doubt it stays (`poolDead`); borrowed references (`lend`, `borrow`) always do, as a number does not tell who has it. Of all these the last
  2048 to 4096 are kept. `tests/capi/loop.c`, `tests/packages/gevent_long.py`.
- C stacks (greenlet): `datastack_top` of the thread's state, which greenlet saves and exchanges with the stack, holds the number of the stack; `stackMoved` changes
  what Lean keeps in global cells about the calls in progress. A stack that is left is kept in `stacks` until it runs again or its memory is given back
  (`arenaFree` → `dropStack`), also one without a frame of Python, such as that of gevent's hub: a stack that is not found there is a new one, and begins with
  the depth of the one that ran before. What is given back after a call of C code (`nested`) is given back after `moved`: that code may have left the stack and come back.
  `tests/packages/gevent_long.py` reads what is left of the limits, and the memory, before and after thousands of greenlets. `f_frame` of a frame and `cframe->current_frame` are NULL.
- A `_PyInterpreterFrame` exists only for a function that evaluates frames (PEP 523, `Capi/Frame.lean`): the block is made for each call from the frame of Lean, and what
  C changed in it is taken back by `_PyEval_EvalFrameDefault`. It is given back once the function has returned. What cannot be taken back raises `NotImplementedError`.
- `wr_object` of a weak reference to a value of Lean is `None`: `PyWeakref_GET_OBJECT` sees only objects of C, `PyWeakref_GetObject` sees all.
- Buffers: `suboffsets` are not supported. What replaces the allocator of objects (`PyMem_SetAllocator`) must end in a call of the one it replaces.
- Several interpreters (`State.lean`, `Subinterp.lean`): all share one lock, also with `PyInterpreterConfig_OWN_GIL`. What each has of its own stands in global cells, listed in
  `VM/Lib/Interps.lean`, whose contents `enterInterp` exchanges when the state of another interpreter becomes the current one; `VM/interp_cells.txt` says why each other cell is
  common, `tests/cells.py` checks that none is forgotten. What CPython has in `PyThreadState` belongs to a thread in one interpreter: `TState`
  (`VM/Lib/Thread.lean`), which `load` exchanges first; its comment says where each field of `PyThreadState` is. The number of the interpreter stands in the high 16 bits of the words of owners and of the keys of weak references: what
  ends while another one runs waits for its own. Built-in types and the classes of modules written in Lean are common to all. `PyInterpreterState_New` alone raises: an
  interpreter is made and ended whole. A thread that calls `PyThreadState_Swap` may not have the lock: it looks at its own state (`current`), never at `tstate`.
- `ml_meth` is read at each call, for functions of extensions and for those of Lean that C was given (`defFor`, `TypeApi.lean`): C code may put another function there, as `time-machine`
  does with `time.time`. The `PyMethodDef` made for a function of Lean has the `ml_flags` of CPython (`Bytecode/method_flags.txt`), and its `ml_meth` can be called by hand as they say.
  What the evaluator does without a call (`list.append`, `Eval.lean`) does not see the replacement, no more than CPython's specialized instructions do.
- The collector and several interpreters: `worlds` (`Obj.lean`) is the root of the cells that it remembers. It holds `sys.modules`, `sys` and `builtins` of the
  interpreter that runs, what the running frames hold during a search (`Gc.inFrames`), and one cell with those three for each of the other interpreters,
  which `enterInterp` fills when it leaves one: what is known of their objects so stays true while they do not run.
- `calmIn` and `calmOut` (`Core.lean`): the quick passage between Lean and C when nothing waits (no lent object, no pending call, no other thread that asks for the lock).
