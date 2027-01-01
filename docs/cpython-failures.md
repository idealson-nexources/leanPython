# The 26 failures of CPython's suite at 54ee66ef, compared with CPython

1 January 2027, Linux x86-64, 4 processors, as root. `./test_cpython.sh` without names: 438 files, 42,824 tests run, 2,102 skipped, **26 failures** (a test that fails for several cases is counted each time). Then the 18 files concerned were run by CPython 3.12.16 itself, on the same machine and with the same runner (`tests/cpython/run.py`, 20 s for a test), and the slow ones again by leanPython with 900 s for a test.

| Kind | Failures | Tests | CPython here | leanPython with 900 s |
|---|---|---|---|---|
| **The machine**: CPython fails too | 5 | `test_urllib` two tests on a URL with a control character (a proxy is set; without it both interpreters pass); `test_socket` `ThreadedVSOCKSocketStreamTest.testStream`, twice (`/dev/vsock` without a device); `test_regrtest` `test_unicode_guard_env` (the variable is set by `regrtest`) | fails | not tried |
| **Too slow in 20 s** for both | 1 | `test_json` `test_highly_nested_objects_encoding` | fails at 20 s | passes (the whole file: 344 s) |
| **Too slow in 20 s**, here only | 7 | `test_hashlib` `test_sha256_update_over_4gb`; `test_lib2to3` `test_all_project_files`; `test_math` `test_sumprod_stress`; `test_tokenize` `test_random_files`, two files; `test_unparse` `test_files`; `test_capi` `test_trashcan_python_class2` | passes | passes |
| **How the suite is installed for the run** | 4 | `test_asdl_parser`; `test_compileall` `HardlinkDedupTests…test_import`, two classes; `test_pydoc` `test_synopsis_sourceless` | passes, from its own checkout | not tried: not a matter of time |
| **Real differences**, known and kept | 9 | see below | passes | not tried but for `test_capi`, whose three fail again |

The nine differences; `tests/cpython/known.txt` says why each is kept:

| Test | Difference |
|---|---|
| `test_capi` `test_c_subclass_of_heap_ctype_with_del_modifying_dunder_class_only_decrefs_once` | `Py_REFCNT` in C counts the references of C only |
| `test_capi` `test_gc_visit_objects_basic` | `PyUnstable_GC_VisitObjects` does not see a list that only C holds |
| `test_capi` `test_tuple_set_item` | C code that writes into a tuple that the program holds changes only what C sees |
| `test_dict` `test_splittable_popitem` | dicts have one form of table: `sys.getsizeof` does not change with it |
| `test_gc` `test_function_tp_clear_leaves_consistent_state` | garbage is emptied in another order than by `tp_clear` |
| `test_genexps` | `id()` of an object that ended is not given at once to the next one |
| `test_sys` `test_objecttypes` | `sys.getsizeof` of a list or of the dict of an instance |
| `test_sys` `test_subinterp_intern_dynamically_allocated` | one table of interned texts for all interpreters of the process |
| `test_sysconfig` `test_user_similar` | the library is in the binary and not below `sys.prefix` |

Not said by this table: `test_capi` runs 671 tests here and 678 with CPython, which skips 15 where leanPython skips 24; nor what the files without a result (27, for want of a system, a device or a resource) would give.

Eight of the 26 had no line in `known.txt` before this comparison: four are of the machine and four of the delay, as above. They have one now.
