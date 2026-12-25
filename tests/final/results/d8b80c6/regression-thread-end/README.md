# A thread that ends gives its heap back twice: rare crash, new since eb7f222

`ends.py`, `ends2.py` and `late.c` are in `tests/final/threads/`: `gcc -shared -fPIC -O1 late.c -o late.so -ldl; LD_PRELOAD=$PWD/late.so leanPython ends2.py 3 1`

| 30 runs of 3 s with `late.so`, crashes (SIGSEGV) | `ends.py` | `ends2.py` |
|---|---|---|
| `d8b80c6` | 11 | 30 |
| `7234f46` | 6 | 30 |
| `d8b80c6`, `NODTOR=1` | 0 | 0 |
| `eb7f222` | 0 | 0 |
| `85c881c` | 0 | 0 |

CPython 3.12.16: `ends.py` 10 times, no crash. Without `late.so`, on `d8b80c6`: `ends.py` on one processor 1 of 8, then 1 of 60;
`test_multiprocessing_fork.test_manager`, class `WithManagerTestCondition`, 2 of 40, then 2 of 60 (`7234f46`: 1 of 60).

Cause: operation 11 of `lp_turn` (`VM/Ffi.lean`, commit `0b13cfc`) calls `mi_thread_done()`. Seen with gdb for each thread: `pthread_setspecific(0, X)`,
then `_mi_meta_free(X, 8104)` in that call, then `_mi_thread_done(X)` by the destructor of the key in the C library (`__nptl_deallocate_tsd`): the key
still has X. While nobody has taken X again it holds zeros, and the second call returns at once. When another thread took it in between, its content is read
as a `tld`: crash. `late.so` only makes that time longer (up to 3 ms at the end of each thread); `NODTOR=1` leaves the destructor out.
