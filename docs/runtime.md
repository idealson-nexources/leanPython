# Collector, finalizers, threads, memory, signals, locales, sockets

## How it holds together
- **End of an object.** Lean frees at the last reference. `mkGuard` (key) and `mkOwner` (the cell itself), in `VM/Value.lean`, report it: `deadKeys`, `deadObjs`, `deadRefs`, then `attention := true`. The next safe point (a statement, or the return of a call) clears weak references, runs `__del__` and callbacks, answers signals: `attendHook`, `VM/Obj.lean`.
- **Cycles.** `VM/Gc.lean`; its head explains the method and lists every piece of C that writes into an object of Lean. The collector of C types is `VM/Capi/Collect.lean`.
- **Turn (GIL).** `VM/Lib/Thread.lean`: `gilPrim` (one mutex, three conditions), `yieldTurn` (another thread waits and `sys.setswitchinterval` has passed), `suspend`/`resume`. The state of a thread is in global cells while it runs and in a `TState` otherwise; its comment says where each field of `PyThreadState` is. A program with one thread does not give its turn: `shared` says when another thread may want it (one of Python, or one that C started: an extension module is loaded, or C has a function made by ctypes). Such a thread of C comes in by `comeIn` (ctypes, callbacks of libraries) or `PyGILState_Ensure`, begins with nothing and leaves nothing.
- **Blocking calls.** `blocking` in `VM/Ffi.lean` gives the turn and takes it back, and keeps `errno`; `withTurn` is for C code that calls us.
- **Interpreters.** An object that ends while another interpreter runs waits in `awayKeys`/`awayObjs`. Ask only through `hasEnded`, `endedKeys`, `waitingObjs`.
- **Fork.** `forkWith` in `VM/Lib/Posix.lean`: hooks of Python, import lock, `beforeFork`, `afterForkChild`. `_posixsubprocess.fork_exec` is `forkExec` in `VM/Lib/Time.lean`.
- **Addresses.** Servers limit them (`RLIMIT_AS`; Odoo: 2,560 MB) or watch them (the size that `psutil` calls `vms`), so what is reserved counts as much as what is used. Left alone, the runtime reserves 3 GB: `early` in `Main.lean`, which the loader calls before the runtime starts, sees to it (its comment says what it does). A thread takes its stack and nothing else: 8 MB, 16 if the recursion limit is above 1,500 when it starts, 64 above 3,000 (`startThread`).
- **Stack of the first thread.** The program runs on the stack that the system gave to the process: it takes addresses only as it grows, up to `RLIMIT_STACK`, and to the first mapping below it. `Ffi.stackLimit` raises that limit to 256 MB, or as far as nothing stands below (120 MB when addresses are not random, as under `gdb` and `setarch -R`), and `stackLow` (`VM/Obj.lean`) refuses to go further than the limit less 4 MB: the end is always a `RecursionError`. The program and its children know the limit that was given, not ours: `resource` tells that one, and `fork_exec`, `execve` and `posix_spawn` put it back. Every recursion written in Lean must ask what is left: `recurse`, `callV` and `askRoom` raise `RecursionError`; what cannot raise stops at `stackOut`; what cannot ask on its way, because it is pure (the parser, `ast`) or for its cost (the compiler), gets the depth that it may reach from `stackRoom`. `tests/conformance/nested_values.py` has the kinds of values that can be nested. One case is left as in CPython, which ends there too: `isinstance` and `issubclass` with tuples 10,000 levels deep, in a thread that C made with 256 KB of stack.
- **Memory that the system refuses.** Lean's runtime stops the process when an allocation fails (`INTERNAL PANIC: out of memory`), and nothing can be raised from there. So:
  1. what a program asks for at once goes through `sizeOk`, `roomM` or `listPush` (`VM/Obj.lean`, `VM/Ffi.lean`), which try the size first and raise `MemoryError`: nothing was done yet;
  2. for all the rest, when there is a limit, 1/16 of it is kept aside (`keepAside`, `VM/Value.lean`), at the start or when `resource.setrlimit` sets one. The allocator calls `lowMemory` before it gives up: half of what was kept is given back, and it tries again. *The allocation succeeds*, so the statement that was running ends with its right value and its effects, and `MemoryError` is raised by the next safe point, before the next statement (or the next turn of a comprehension): no statement seems to have succeeded with a wrong value. A `try` around the last statement alone does not catch it; CPython raises within the statement. What is kept aside is taken again once the program has freed enough;
  3. a thread that cannot start raises `RuntimeError` (`newThread`, `VM/Lib/Thread.lean`; Lean's own function stops the process).

  Without a limit nothing is kept, and the memory of the machine ends as for any program. What still stops the process: one allocation larger than what is kept, in a function that does not try it first.
- **Signals.** `VM/Lib/Time.lean`: the handler in C only takes a note (`sigState`) and sets `attention`; `runSignals` calls Python in the main thread. `quietRuntime` makes the threads of Lean's runtime block all signals (it sends them signal 64; tell `gdb`: `handle SIG64 nostop noprint pass`).
- **Locales.** `VM/Lib/Misc.lean` (`decodeLocale`, `decodeOf`, `numbers`); format code `n` in `VM/NumFmt.lean` through the cell `numLocale` of `VM/Ops.lean`; `strftime` calls `wcsftime`. Nothing is asked of the C library before a format needs it.
- **Sockets.** `VM/Lib/Socket.lean`, after `socketmodule.c`: constants, `sockaddr` of each family, ancillary data. No Bluetooth.

## Rules
1. A C snippet that writes into an object of Lean marks the cell or says why not (`-- writes: …`) and is named in the head of `Gc.lean`: `tests/writes.py`. A value read behind a condition uses `andAlso`: `tests/reads.py`.
2. A new global cell is of the process, of the interpreter or of the thread: say which in `VM/interp_cells.txt` (`tests/cells.py` checks). A mark put around something that may give the turn (Python code, a file, SQL) goes in the object itself or by thread (`ByThread`, `mine`, `setMine` in `VM/Obj.lean`), never on a stack common to all threads: the next one would take out the mark of another.
3. An address kept without a count may belong to a dead object, or to a new one at the same place. Ask `hasEnded` before giving a count to it. Such a fault may show in one run of 16 only (counts of Lean 4.37 are "sticky" between 0x90000000 and 0x9fffffff): run 100 times, not once.
4. After a fork no lock and no `IO.Ref` is safe: another thread may have held it. Make it anew in `afterForkChild`.
5. Never call Python code with the turn given, nor block with it held.
6. A finalizer may change what the caller was reading: keep the value, not its place.
7. Verify a change with `LEANPYTHON_GCCHECK=1`, and count the instructions of calls: a check in `Cell.get` or in a call is paid by everything.
8. A test that passes alone and fails among others is often the load or the state left by its neighbours: run both on CPython before correcting.

## What remains, in order
1. What the last statement of a function released is finalized once the function is left. A correction was tried: it moved the line seen by a suspended generator (`tests/conformance/finalizer_line.py`) and made calls 0.3 % slower.
2. The limits of the README about finalizers, `_PyRuntime`, frozen modules: decide which are worth it.
3. `fcntl`: some `I_*` constants; Bluetooth addresses.
4. Attributes that built-in classes define themselves or inherit: small differences in their `__dict__`.
5. Values take more memory than in CPython: the server of Odoo with 34 applications holds up to 1,030 MB after 1,800 requests, against 330 (nothing leaks: the same requests again add nothing).

## The final measure

How to make it again, step by step, with the tools: `tests/final/README.md`.
