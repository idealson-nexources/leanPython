# Collector, finalizers, threads, signals, locales, sockets

## How it holds together
- **End of an object.** Lean frees at the last reference. `mkGuard` (key) and `mkOwner` (the cell itself), in `VM/Value.lean`, report it: `deadKeys`, `deadObjs`, `deadRefs`, then `attention := true`. The next safe point (a statement, or the return of a call) clears weak references, runs `__del__` and callbacks, answers signals: `attendHook`, `VM/Obj.lean`.
- **Cycles.** `VM/Gc.lean`; its head explains the method and lists every piece of C that writes into an object of Lean. The collector of C types is `VM/Capi/Collect.lean`.
- **Turn (GIL).** `VM/Lib/Thread.lean`: `gilPrim` (one mutex, three conditions), `yieldTurn` (another thread waits and `sys.setswitchinterval` has passed), `suspend`/`resume`. The state of a thread is in global cells while it runs and in a `TState` otherwise; its comment says where each field of `PyThreadState` is.
- **Blocking calls.** `blocking` in `VM/Ffi.lean` gives the turn and takes it back, and keeps `errno`; `withTurn` is for C code that calls us.
- **Interpreters.** An object that ends while another interpreter runs waits in `awayKeys`/`awayObjs`. Ask only through `hasEnded`, `endedKeys`, `waitingObjs`.
- **Fork.** `forkWith` in `VM/Lib/Posix.lean`: hooks of Python, import lock, `beforeFork`, `afterForkChild`. `_posixsubprocess.fork_exec` is `forkExec` in `VM/Lib/Time.lean`.
- **Signals.** `VM/Lib/Time.lean`: the handler in C only takes a note (`sigState`) and sets `attention`; `runSignals` calls Python in the main thread. `quietRuntime` makes the threads of Lean's runtime block all signals (it sends them signal 64; tell `gdb`: `handle SIG64 nostop noprint pass`).
- **Locales.** `VM/Lib/Misc.lean` (`decodeLocale`, `decodeOf`, `numbers`); format code `n` in `VM/NumFmt.lean` through the cell `numLocale` of `VM/Ops.lean`; `strftime` calls `wcsftime`. Nothing is asked of the C library before a format needs it.
- **Sockets.** `VM/Lib/Socket.lean`, after `socketmodule.c`: constants, `sockaddr` of each family, ancillary data. No Bluetooth.

## Rules
1. A C snippet that writes into an object of Lean marks the cell or says why not (`-- writes: …`) and is named in the head of `Gc.lean`: `tests/writes.py`. A value read behind a condition uses `andAlso`: `tests/reads.py`.
2. A new global cell is of the process, of the interpreter or of the thread: say which in `tests/cells.py`.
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
5. `test_set.test_hash_effectiveness` took 376 s alone against 0.5 s, on a loaded machine, but less than 27 s within its file. Not explained.

## The final measure

How to make it again, step by step, with the tools: `tests/final/README.md`.
