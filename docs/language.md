# The language side: from source to execution, bytecode, tracing, tracemalloc

What works and what does not is in `README.md` ("What has been done", "Known limitations", "Design"). This page says where it is in the code, which rules hold it together, and what comes next. Paths are under `LeanPython/VM/`.

## How it holds together

| Step | Files | In one sentence |
|---|---|---|
| Text to tree | `Tokens.lean`, `Syntax.lean`, `Parse.lean` | hand-written parser for valid programs; `Grammar.lean` runs CPython's grammar (`python.gram`) only to find the message of a syntax error |
| Tree to IR | `Symtab.lean`, `Compile.lean`, `Code.lean` | scopes after `symtable.c`, then an IR close to the tree, with numbered slots |
| Execution | `Eval.lean` (`runBody`, `callFunc`, `genResume`; `lightGo` for simple generators) | walks the IR; generators are explicit continuations. This is what runs nearly all the time |
| Bytecode, on request | `Bytecode/`: `Fold`, `Codegen`, `Flow`, `Assemble`, `Op`; `CodeType` | ports of `ast_opt.c`, `compile.c`, `flowgraph.c`, `assemble.c`: `co_code`, tables, constants, `dis`, `marshal` |
| Running bytecode | `Bytecode/Run.lean` (`go`, `rare`, `unwind`), `Jump.lean`, `Spec.lean` | for code that is traced, monitored or shown with specialized forms, or that has no source; three to five times slower than the tree |
| Cache of compiled code | `Tree.lean`, `readPyc`/`ownPyc` in `Eval.lean`, `Lib/Marshal.lean` | the IR as bytes; `LEANPYTHON_CACHE` names the folder |
| Observation | `Monitor.lean`, `traceFn`/`tracing` in `Eval.lean`, `Lib/Tracemalloc.lean` | events and allocations, told by the evaluator |

- **Which of the two runs?** `traced` and `observed` (`Eval.lean`) decide when a function is made or called: bytecode if tracing or monitoring is on, if the code names a function that begins it (`isTracer` in `Compile.lean`), or if specialized forms are wanted (`observes`; `-X adaptive` means everywhere). Code read from a `.pyc` starts as bytecode; `asTree` (`CodeType.lean`) gives it its tree after about 200 calls, if the source still gives the same bytecode.
- **`.pyc` files** have CPython's format, with a mark of ours after the data (`pycEnd` in `Tree.lean`) that says which source they come from. If the mark holds, the tree comes from the cache, which is much faster to read, or from the source compiled again where `.pyc` files may be written. In all other cases the bytecode of the file is run.
- **`attention`** is one flag that the evaluator reads before each statement (`attending`): signals, thread switches, pending finalizers, tracing and `tracemalloc` all set it. Everything rare stands behind it, so that ordinary code pays for one read only.
- **`tracemalloc`** asks nothing of the objects: the evaluator tells of each value it gets (`memSee`) while `memOn` is set, and a bit in the object's header says that it is known. The top of `Lib/Tracemalloc.lean` explains it, with the differences from CPython.

## Rules

1. The tree and the bytecode must give the same result. A change of an operation in `Eval.lean` has its counterpart in `Bytecode/Run.lean`; run the program also with `-X adaptive`.
2. Code that ran as a tree when tracing began stays a tree until it is called again.
3. Specialized instructions are shown and never executed: `Spec.lean` must not change a result.
4. Never add work to the ordinary path: put it behind `attending`, in a function marked `@[noinline]`, and measure in instructions (`perf stat -e instructions:u` or valgrind), not in time.
5. A change in one of the files listed in `Tree.version` makes a new folder in the cache. A change elsewhere does not: when a result depends on compiled code, try again with an empty `LEANPYTHON_CACHE`.
6. One tree in the cache can decide whether a test passes with `.pyc` files (`test_09` below): compare two binaries only with a new cache for each.
7. A finalizer never runs in the middle of an operation: what is released waits for `runPending` (`Obj.lean`). Whoever adds a call to it decides which line and which function the finalizer sees.
8. A dict or a list that the evaluator holds while it calls the program must be read again afterwards; a second reference to an array makes the next write copy it whole.
9. **The order of a set is a result**: programs show it, and depend on it. `PSet` (`Value.lean`) is the table of `setobject.c`, and what matters is not only where an element goes but when the table grows, and from which table it is made again: `spread` (`set_table_resize`), `insertAt` (`set_add_entry`, which takes the last deleted place that it met), `absorb` (`set_merge`), `reserve` (from a dict). A set of constants in the source goes through a `frozenset` built twice (`constSet` in `Ops.lean`), since the compiler of CPython does so. Checked by `tests/conformance/set_order.py`.
10. **The iterator first, then the length**: `toArr` is `PySequence_List`, `fastArr` is `PySequence_Fast` (it asks the length of the iterator, not of the object), `drain (← getIter v)` asks for no length. Choose the one that the C source uses: `tests/conformance/length_asked.py` shows the calls that a program sees.
11. **Names of arguments are texts** (`Kw`), and the keys of `**` may be instances of a subclass of `str`, two of them with the same text. Where a key becomes a name, use `argName`; where names become keys again (a dictionary, the names given to C), `argKey` or `dictOfKw`: the first makes for such a key a text of its own, by whose address the second finds it (`ownNames`, `Obj.lean`). Make the call with `withNames` or `callNamed`, which forget these texts when it is over. A built-in function that reads `kw` by hand calls `onlyNamed` or `namedOnce`, otherwise it would not see one of two such arguments. `getattr` and its kind have `attrByKey` (`Ops.lean`). Programs: `tests/conformance/keyword_keys*.py`, `attribute_keys.py`.
12. `tests/reads.py`, `tests/writes.py`, `tests/cells.py` and `tests/turns.py` refuse four kinds of silent faults. They say how to mark an exception.
13. **A name in a dict may meet a key that is no plain text**, and its `__eq__` decides then. `Dict.getStr?`, `setStr` and `eraseStr` compare texts only: they are for what the interpreter alone uses. What a program can see goes through `Dict.ask`, `askStr`, `putStr` and `dropStr` (`Value.lean`), or `dictGetR`, `dictSetR` and `dictDel` (`Ops.lean`), which also begin again when an `__eq__` changed the dict. The searches in C know only texts: they stop at the first key with the same hash that must be asked (`Dict.unsure`; `dictStr` answers `dummy`), and cost nothing more for the others. A key of a class derived from `str` counts as its text while no class of the MRO that is not built in defines `__eq__` (`ClassData.ownEq`: who sets an MRO, or `__eq__` in a class, keeps it true). An exception of such an `__eq__` means "no such attribute" where CPython calls `_PyType_Lookup` (`mroAsked`), and is raised elsewhere. Programs: `tests/conformance/own_eq_names.py`, `own_eq_keys.py`.
14. **Globals and built-in names that are no plain dict** (`exec(code, mapping)`, `__builtins__`): frames and functions keep a dict (`globals`, `builtins`), and that for the built-in names is then an empty one that leads to the objects given (`oddSeen`, `standFor`, `Eval.lean`). So an ordinary program pays nothing: the mapping is asked when a name is in neither dict. A mapping with a `__getitem__` of its own must also be asked for the names that it holds as such: only bytecode does that (`lookupAsked`), so the code run with it is bytecode (`codedFor`). Whoever shows or hands on the globals or the built-in names uses `globalsOf` and `builtinsOf`; `LOAD_NAME` (`lookupName`) does not ask the globals, `LOAD_GLOBAL` and the scopes of annotations do.

## What remains, in order

Every known difference, with a program and both outputs: [next-language.md](next-language.md). This list: the tests of CPython's suite behind some of them, and what was tried.

1. **`opcode` events for a function that already runs** when a function that it calls sets the trace function (`test_sys_settrace`, `test_09`). It passes only if the file comes from its `.pyc` and the cache has no tree of it. A guess at the way: turn a waiting frame into bytecode at the call that it is in; or run as bytecode what calls a function that `isTracer` accepts.
2. **`test_ast`, two tests.** `test_issue31592`: names are normalized without calling `unicodedata.normalize`, so a program that replaced it is not heard. `test_singletons`: `compile` copies the constants of a tree made by hand, so a tuple put there is not the very object that comes back.
3. **`test_frame.test_sneaky_frame_object`**: a collection that begins while a traced generator is resumed sees its frame; CPython's comes before the frame object is made.
4. **The line that a finalizer sees after the last statement of a function** (`test_warnings.test_tracemalloc`: a `ResourceWarning` names the caller's line). A correction was written and withdrawn: `if ← attending then runPending` at the end of `runBody`, in `lightGo` when a generator ends or waits, and in `genFull`. It repaired the test, but a finalizer at the `yield` of a suspended generator still gave wrong lines in two cases, and calls cost 0.08 to 0.27 % more instructions. To be taken up again with both solved.
5. **Watchers of dicts, functions and code objects** (`test_capi.test_watchers`): they raise `NotImplementedError` (`noWatch` in `Capi/Dict.lean`, `noWatchers` in `Capi/Frame.lean`). Those of types work and are the model (`Capi/Watch.lean`). Functions and code objects are the easy part (made, changed, ended). For dicts every write must look at a mark: a guess is that a bit in the header of the cell, as `tracemalloc` has, keeps this free for the others.
6. **PEP 523**, replacing the evaluation of frames from C (`Test_Pep523API` in `test_capi.test_misc`). Our frames are not `_PyInterpreterFrame`, and `_PyEval_EvalFrameDefault` raises. Do it only if a replacement function can be given a true frame.
7. **`tests/conformance/bytes_identity.py` under `-X adaptive`**: equal `bytes` constants of one function or module are not one object there (three lines of the output). A guess: the constants of the bytecode are made separately from those inside its tuples.
8. **Speed of generators and coroutines**: part of the continuous work in the README; start at `lightGo` and `genResume`.

## Checks

| What changed | Commands |
|---|---|
| Anything | `lake build`, `lake test`, `./test_conformance.sh`, again with `LEANPYTHON_GCCHECK=1`; `python3 -I tests/reads.py` (and `writes.py`, `cells.py`, `turns.py`): silent when all is well |
| Parser, scopes, IR | `./test_cpython.sh test_grammar test_syntax test_symtable test_scope test_generators test_coroutines test_ast test_compile` |
| Bytecode, `.pyc` | `./test_cpython.sh test_dis test_code test_peepholer test_marshal test_opcache test_compileall test_importlib` |
| Tracing | `./test_cpython.sh test_sys_settrace test_sys_setprofile test_monitoring test_bdb test_pdb test_frame` |
| `tracemalloc` | `./test_cpython.sh test_tracemalloc`, `./test_conformance.sh tracemalloc_lines tracemalloc_pyc`; once with the `.pyc` files of the suite and once without |
