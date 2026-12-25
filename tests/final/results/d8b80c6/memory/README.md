# When the addresses are limited (RLIMIT_AS), d8b80c6

`tests/final/memory.sh 2560 1280` ran all 669 parts of CPython's suite with ours and with CPython: `suite.txt`.

- 2560 MB: nothing that the limit causes. The one crash (`test_manager`) is `../regression-thread-end/`, which comes without a limit too.
- 1280 MB: one part, `test_itertools`, `INTERNAL PANIC: out of memory` in `test_tee_del_backward` (20 million items behind a `tee`), each of 5 times.
  `tee.py N`: 75 bytes for an item that `tee` keeps, CPython 9. The whole part takes 2137 MB of memory at most, CPython 199. Not new: `85c881c` 74 bytes, and it panics too.
- CPython itself, only with the limit: 5 tests of 2 parts fail at 2560 MB, 26 of 6 parts at 1280 MB.

`one-call.py NAME`, 400 MB: all the memory is spent inside one call of a built-in function.

| | CPython | ours |
|---|---|---|
| `list` `sorted` `tuple` `join` `product` `permutations` | MemoryError | MemoryError |
| `tee-fast` `set` `dict.fromkeys` `extend` `Counter` `groupby` (`batched`) | MemoryError | INTERNAL PANIC |
| `deque` | SystemError (its own fault) | INTERNAL PANIC |
| `split` (30 million words of one letter) | done | INTERNAL PANIC |
| `tee` | over 100 s | over 100 s |

Small objects made one by one by Python code (lists, dicts, integers, texts, a chain of tuples) raise MemoryError in both.
