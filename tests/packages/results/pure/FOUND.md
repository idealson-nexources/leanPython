# What the own tests of packages in pure Python showed

Compared test by test with CPython 3.12.16 (`tests/packages/pure.py`). Defects of LeanPython only; each was reduced to a small program.

| found with | version | program | CPython | LeanPython | state |
|---|---|---|---|---|---|
| starlette, test_gzip | 82c36f9 and before | `threading.Thread(target=zlib.compress, args=(os.urandom(65536),)).start()` | nothing | signal 11: `Zlib.tokens` and its `next` call each other once a byte, the stack of the thread is too small | told to the pilot |
| anyio, test_taskgroups | 82c36f9 | `ExceptionGroup("g", [ValueError(1), TypeError(2)]).split(ValueError)[0].__suppress_context__`, the same with `subgroup` and after `except*` | True | False | told to « langage » |
| anyio, starlette | 82c36f9 | `async for` in an asynchronous generator over an object whose `__anext__` is a coroutine function | works | TypeError | known, corrected by f2edbc7 |
