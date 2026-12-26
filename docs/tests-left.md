# The tests that fail here only: what each would take

Of CPython's 42,871 tests, 25 failed here only on b25a4ef (`tests/final/results/b25a4ef`). This page says what became of each, for the owner to decide. **Nothing of the solutions below was written or measured**: the prices are read from the code, and are opinions until somebody measures.

| | Tests |
| --- | --- |
| mended, for functions of the same file (`docs/language.md`, "What remains", 1) | `test_sys_settrace` `test_09` |
| the machine: `/nonexistent` exists, CPython fails too | `test_realpath_invalid_paths` |
| where the suite stands in the measure; they pass, with nothing changed, when real files are in `PREFIX/lib/python3.12` with the suite beside them, and `LEANPYTHON_LIB` names them | `test_stdlib_validates`, four of `test_finder`, `test_mixed_case_module_names`, `test_user_similar` |
| decided: compiled code is kept in a cache, not beside the library | `test_synopsis_sourceless` |
| below | 15 |

## 1. Surrogates in texts (3 tests)

`test_codecs`, `test_function_checksum`, `test_method_checksum`. The only case where a program that is no test gets a wrong answer: `chr(0xF1800) == "\ud800"` is true.

- **Why**: a text is a `String` of Lean, whose characters exclude surrogates; they stand at U+F1800 to U+F1FFF.
- **Solution**: one more constructor of `Value`, for texts that hold a surrogate and for these only: an array of code points. All other texts stay as they are.
- **Price**: `.str` stands in about 2,080 places of 111 files. Each must take the other form or refuse it; one that is forgotten says "not a text", which is worse than today. Names, keys of dicts, files, `re` and the C API come first. Speed and memory of ordinary texts: nothing expected, as their form does not change; one more case in the slow ways. Proofs: those on texts stay true, for they speak of `String`; the new form needs its own.
- **Advice**: worth it, as a work of its own and not beside others. Before it, the order of texts alone can be corrected (`next-language.md`, 4.1).

## 2. C code that writes into a tuple (1 test)

`test_tuple_set_item`: `PyTuple_SET_ITEM` on a tuple that the program holds.

- **Why**: a tuple is `.tuple (a : Array Value)`, a value that does not change; C writes into its copy.
- **Solution**: a tuple as a cell, like a list; or, when C gives a tuple back, compare its copy with ours, and write into the array in place.
- **Price**: the first takes one more object for each tuple, in all programs, and what is proved or supposed of tuples as values is lost. The second changes a value that Lean holds to be immutable: a theorem about it could be false of the program.
- **Advice**: no. CPython's documentation allows this macro only for new tuples, and these work.

## 3. `Py_REFCNT` in C (1 test)

`test_c_subclass_of_heap_ctype_with_del_modifying_dunder_class_only_decrefs_once`.

- **Why**: the macro reads `ob_refcnt` in the block that C sees. It counts the references of C; those of the program are in Lean's own count.
- **Solution**: put the true number there each time that C is entered; or have each copy of a reference in Lean write it.
- **Price**: the first goes through all blocks that C has, at every call of an extension, and is false again as soon as C calls back. The second is a write at each copy of a reference, everywhere.
- **Advice**: no. `sys.getrefcount` tells the truth, and C code that asks "am I the only one?" about its own new objects is answered rightly.

## 4. `PyUnstable_GC_VisitObjects` (1 test)

`test_gc_visit_objects_basic`: a list that only C holds is not visited.

- **Solution**: a chain of the containers that C makes, as CPython has one of all containers.
- **Price**: two writes for each container that C makes, and two when it ends; all extension modules pay.
- **Advice**: no: a function for debugging, called unstable by CPython.

## 5. `PyObj_FromPtr(id(text))` (1 test)

- **Why**: `id()` of a text is the address of a block of Lean; C needs the address of a block of its own form.
- **Solution**: recognise an address of Lean when C gives one, and make the block of C for it then.
- **Price**: nothing knows that the address is still alive, no more than in CPython; but here a wrong one must first be told from an address of C, at each entry from C that takes an object. Doing it in `PyObj_FromPtr` alone is cheap, and serves only programs that do this.
- **Advice**: possible in that one function, of little use.

## 6. `sys.getsizeof` (2 tests)

`test_splittable_popitem`, `test_objecttypes`. With all errors of the second collected instead of the first only, three differences are left on Linux: a list made by `list()` (64 for 72 bytes: CPython takes an even number of places), the `__dict__` of an instance (64 for 72), and a text once it was compiled (60 for 64: CPython keeps its form in UTF-8 in the object).

- **Why**: our numbers are those of CPython for the same content, without its history: places taken in advance by `append`, keys that instances share, a second form of a text. The dicts in columns do share keys, but not as CPython does: `popitem` leaves them shared, so the true size does not grow, as the test wants.
- **Solution**: keep the number of places that CPython would have in each list, dict and text, for `getsizeof` alone; or tell the size of our own objects.
- **Price**: the first is a word in each object and a computation at each `append`, for places that do not exist: an invented result. The second is true, and further from CPython than now.
- **Advice**: no.

## 7. `id()` used again (1 test)

`test_genexps`: ten tuples made one after the other have one address in CPython.

- **Why**: the allocator (mimalloc) gives a freed block back later, not to the next object of that size.
- **Solution**: lists of free tuples by size, as CPython has.
- **Price**: a test at each allocation and each release of a tuple, inside Lean's runtime, which is not ours. It might even gain speed; nobody has measured.
- **Advice**: not for the test. If somebody studies allocation for speed, look at it then.

## 8. Order in which garbage is emptied (1 test)

`test_function_tp_clear_leaves_consistent_state`: a finalizer that runs while garbage is emptied asks a weak reference for a function of that garbage. CPython gives the function, half emptied (its name is `""`); here the reference is dead and gives `None`.

- **Why**: `Found.clear` (`Gc.lean`) takes the contents out of all cells first, then releases them. So no code ever sees a cell half emptied.
- **Solution**: empty one object after the other, in the order of their age, each kind leaving what `tp_clear` leaves.
- **Price**: code of the program would run in the middle of the work, among cells of which some are empty: each reader of a cell must stand that. A fault there is a crash.
- **Advice**: no. The test itself says that it mostly checks that nothing crashes, and nothing does.

## 9. Interned texts of each interpreter (1 test)

`test_subinterp_intern_dynamically_allocated`: `sys.intern(s)` in a subinterpreter must not give the object of the main one.

- **Why**: one table for the process; names of attributes and keys are compared by address through it, and compiled code is shared.
- **Solution**: a table for each interpreter.
- **Price**: either names are looked up in the table of the running interpreter, one more reading at each new name, and compiled code is no longer shared; or `sys.intern` alone has its own table, and `sys.intern("x") is` the name `x` of the program becomes false in a subinterpreter, which is worse than now.
- **Advice**: no. A text does not change: a program sees the difference by `id()` only.

## 10. The hash seed in `PyConfig` (3 tests)

`test_init_compat_env`, `test_init_from_config`, `test_init_python_env`: only programs in C that embed the interpreter and choose a seed.

- **Why**: the constant texts of the interpreter have their hashes, and stand in tables by them, when the library has been loaded; `PyConfig` is read later. The start then stops with an error that says what to do.
- **Solution**: start Lean's part at `Py_InitializeFromConfig`; or go through all tables made so far and put the new hashes in.
- **Price**: for the first, some forty functions that C may call before would have to be written in C. For the second, every place that keeps a hash must be known, compiled constants included; one that is forgotten loses a key without an error.
- **Advice**: the first, if a user needs it. `PYTHONHASHSEED`, set before the library is loaded, does the same today.
