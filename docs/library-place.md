# Where the library of the binary is seen: a study

**Decided on 26 December 2026**: answer 1, and `listxattr` mended; not answer 3, of which nothing is in the code. It compares three answers to one question: which directory do `os.__file__`, `sys.path` and `sysconfig` name when the library is inside the binary? Measured on 211df69 and 97c5d8f, Linux x86-64; what was not run is said at the end.

## Today

The library is seen at `BINARY/lib/python3.12` (`Vfs.root`, `libRoot`). `BINARY` is a file, so no real file can ever have such a path: nothing is hidden, nothing is written there by mistake, and a missing file needs no call to the system. The price: the library is not below `sys.prefix`, as every program written for CPython may suppose.

| | main | 1: 97c5d8f | 3: seen in `PREFIX/lib/python3.12` |
| --- | --- | --- | --- |
| `os.__file__` | in the binary | in the binary | in the prefix |
| `sysconfig.get_path("stdlib")` | a directory that does not exist | in the binary | in the prefix |
| `get_python_lib(standard_lib=1)` of setuptools | does not exist | does not exist | right |
| `coverage` without options | counts 4 files of the library | right | right |
| `test_sysconfig.test_user_similar` | passes | fails | passes with the library of the binary; fails with `LEANPYTHON_LIB` |

The last line matters: the measure of the whole suite takes the library from `LEANPYTHON_LIB`, which is not below the prefix either. There, 3 does not bring this test back.

## Tests that 3 would gain

Simulated without code: a prefix with real files of the library and the suite beside them in `lib/python3.12/test`, against the binary's own library; 33 files of the suite. This is the most that 3 can give.

| Test | Now, library of the binary | Simulated |
| --- | --- | --- |
| `test_importlib.frozen.test_finder` (4 tests, 20 subtests) | fail | pass |
| `test_ast` `test_stdlib_validates` | fails | passes |
| `test_pydoc` `test_mixed_case_module_names_are_lower_cased` | fails | passes |
| `test_venv` `test_zippath_from_non_installed_posix` | fails | passes |

Seven, and `test_user_similar` kept. The first six are about the suite not standing beside the library: CPython fails the first four in the same way. They are gained only if the suite is put in the prefix. The seventh has a cause of its own (below, "Without waiting"). `test_compileall` (2 tests) fails in the simulation because of `LEANPYTHON_LIB`, not of the place.

## What wins if a real file is there

This is the danger. `/usr/lib/python3.12` of the machine of this study holds Debian's CPython 3.12.3: 201 entries, `os.py`, `lib-dynload`, `sitecustomize.py`, `EXTERNALLY-MANAGED`. A LeanPython installed as `/usr/bin/…` has this very directory as its place.

- **The real file wins**: the modules frozen in the binary (3.12.16) run with files of another version (3.12.3), and Debian's `sitecustomize.py` runs in our interpreter. Not acceptable.
- **The binary wins**: `open("/usr/lib/python3.12/os.py")` gives our text and `cat` gives Debian's. A program run by us that copies, compares or checks `/usr` (a backup, a package tool) is given wrong data without an error. Not acceptable either.
- **Leave the place to the real one** (what I would do): at the start, one `stat` of `PREFIX/lib/python3.12/os.py`. If it is there, the library stays at `BINARY/lib/python3.12`, as today. Both dangers go away. The price: two places to know and to test, and installing a CPython in the same prefix moves ours at the next start.

If the place is ours, real files still stand among the virtual ones (`site-packages`, `config-3.12-…`, whatever somebody adds). Then:

- **import** in the directory of the library asks the binary only, as `EmbeddedFinder` does now: a file added there is not a module;
- **`stat`, `open`, `listdir`** see both; the binary wins for the names it has.

## What has to change

Nine files of the interpreter:

| File | What |
| --- | --- |
| `VM/Vfs.lean` | the union: what is not ours goes to the system; no tree for `site-packages` |
| `VM/Lib/Posix.lean` | about 30 calls take a path; 4 places ask `Vfs` today (`stat`, `scandir`/`listdir`, `access`, `open`) |
| `VM/Lib/Io.lean` | `open` for writing, which is refused below the root today |
| `Interpreter/Core.lean`, `Places.lean`, `VM/Lib/Sys.lean` | the root is chosen before the prefix is known: the order turns round; the test of `os.py`; `home` |
| `VM/Eval.lean` | `embeddedIn`, `fileIn`: `site-packages` is below the root and is not of the binary |
| `PythonLib/src/_embedded.py` | the same, in `_module_name` |
| `PythonLib/src/_dev/__init__.py` | 97c5d8f is taken back when the place is the prefix |

And the tests, `known.txt`, `limits.py`, the README, `runtime.md`.

**The trap: directories that are not there.** In a new prefix, `lib/python3.12` does not exist on the disk (seen: only `bin` before the first `ensurepip`). `os.makedirs` stops going up at the first directory that exists; it would see the virtual one, then fail to make `site-packages` in it. `pip install` and `ensurepip` would break in every new prefix. So each call that makes a name (`mkdir`, `open` with `O_CREAT`, `rename`, `link`, `symlink`, `mkfifo`) must first make the real directories. Code in C that writes there would still fail.

**Calls that would answer otherwise than now.** `chdir`, `chmod`, `utime`, `remove`, `rename`, `link`, `statvfs`, `readlink` say `ENOTDIR` for a file of the library today, which is true. In the prefix the system would say `ENOENT` for a file that `stat` has just shown. A descriptor of the directory (`os.open`, `dir_fd`, `os.fwalk`, `shutil.rmtree`) shows only the real files. `os.walk(sys.prefix)` finds 966 files that no other program sees.

## Cost

Instructions, by callgrind; an empty program has 60 million.

| | |
| --- | --- |
| first question about a path of the library: the tree is made | 17.4 M (1.6 ms) |
| `os.path.exists` of a missing file elsewhere | 0.03 M |
| the same below the root: no call to the system, but the path is cut and looked up | 0.04 M once the tree is there |
| a call to the system for a missing file | 0.8 µs (with CPython) |

The empty program does not make the tree now. In 3 it asks at each start for `PREFIX/lib/python3.12/site-packages`, below the root: without care, 29 % more instructions. The first name after the root must be looked up without the tree, and `site-packages` sent to the system at once. Every import from `site-packages` takes this way too, so it is the part to measure. The `stat` of `os.py` adds one call to the 118 of an empty program.

## The other parts

- **Cache of compiled code**: the key holds the path (`Tree.cached`). Every module is compiled once more, then copies of a binary in one prefix share the cache, which they do not today.
- **Virtual environments** with links: the prefix comes from `pyvenv.cfg`, the library from the base, as now. With `--copies` the library is that of the copied binary today; it would be seen in the base, though the text comes from the copy: two versions under one path if the base was replaced since.
- **`libpython`**: it stands in `PREFIX/lib`, and names `PREFIX/bin/python3.12/lib` today, a file that may not exist. The new place suits it better.
- **`PYTHONHOME`**, and an embedding program that sets `home`: the root would have to follow them, or stay.
- **Two binaries of different versions in one directory** give one name to two texts. The cache tells them apart by the text; a person who reads a traceback does not.
- **macOS**: the same rule; Homebrew's CPython keeps its library in a framework, so a conflict is less likely (not looked at on a Mac).

## Without waiting (done)

`shutil.copy2` and `copytree` failed on files of the library, because `os.listxattr` said `ENOTDIR` where there are simply no attributes. Now the four functions answer as Linux does for a file on a file system mounted for reading only (`Vfs.xattr`), and `test_zippath_from_non_installed_posix` passes.

## Advice

1, and the few lines for `listxattr`. 3 touches how each path below the prefix is read, adds a second place for the library that is needed because of `/usr`, and brings at most six tests that also depend on where the suite is put, none of them in the measure as it is made now. Its real gain is for programs that join `sys.prefix` and `lib/python3.12` themselves; the only one met so far is `get_python_lib(standard_lib=1)` of setuptools. If more are met, 3 with the rule of `os.py` is the way.

Not run: anything of 3 itself (there is no code), macOS, a LeanPython installed in `/usr`, `--copies` with a replaced base.
