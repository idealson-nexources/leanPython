# The measure of speed

LeanPython against CPython 3.12, and one build of LeanPython against another. The figures of README, section "Performance", come from here.

## What is needed

- Linux, `valgrind`, and Python 3 for the scripts themselves.
- A CPython 3.12 built with PGO and LTO (`./configure --enable-optimizations --with-lto`, or the package of a distribution), named by `CPYTHON`. An ordinary build is much slower: the ratios would flatter LeanPython. The report says which of these options it finds. The figures published up to now are against 3.12.13, built with `--enable-bolt` too.
- For the step `misc`, two packages, used by both interpreters:

  ```bash
  python3.12 -m pip install --target .lake/speed/sites/numpy numpy
  ```

  ```bash
  python3.12 -m pip install --target .lake/speed/sites/greenlet greenlet
  ```

- For the step `spec`, the submodule `references/leanSpec` and its packages, installed once by each interpreter, `lean-multisig-py` left out (`shim/extra` stands for it):

  ```bash
  python3.12 -m pip install --target .lake/speed/leanspec/cpython pydantic httpx aiohttp cryptography numpy numba aioquic pyyaml prometheus-client pycryptodome pytest pytest-asyncio hypothesis
  ```

  The same with `.lake/build/bin/leanPython` and `.lake/speed/leanspec/ours`.

Without these packages, the two steps are left out, with a line that says so. Results and temporary files go to `.lake/speed` (`SPEED_DIR`).

## How to run it

Everything, 1 to 2 hours, on a machine that does nothing else. It can be stopped and started again: what is done is kept for each binary.

```bash
CPYTHON=/usr/bin/python3.12 python3 tests/speed/speed.py .lake/build/bin/leanPython
```

One step (`python3 tests/speed/speed.py` lists them), then the text for README, which goes between the marks `<!-- speed.py … -->`:

```bash
python3 tests/speed/speed.py .lake/build/bin/leanPython instr report
```

```bash
python3 tests/speed/speed.py .lake/build/bin/leanPython readme
```

## How to compare two binaries

Keep a copy of the first one, build the second, then compare all 64 programs, or some, or one statement:

```bash
python3 tests/speed/compare.py old/leanPython .lake/build/bin/leanPython
```

```bash
python3 tests/speed/compare.py old/leanPython .lake/build/bin/leanPython pickle.loads chain
```

```bash
python3 tests/speed/compare.py old/leanPython .lake/build/bin/leanPython -c "d = dict.fromkeys(range(9))" "list(d)" 1000
```

The last column is B / A: below 1, the second is faster. To see where instructions go: `objects.py -f` for a statement, `valgrind --tool=callgrind` and `callgrind_annotate` for a program.

## How to read it

- **Instructions** hardly depend on the load of the machine: a difference of 1 % on the mean of the 64 programs is real. They ignore memory and caches: time, taken on a calm machine only, has the last word.
- Each program starts just after a full garbage collection. The collections that its own allocations cause are counted. A change elsewhere can bring one more or one less: look at the profile before you believe a difference in a single program.
- The first run of a new binary compiles the library, and keeps it in `~/.cache/leanpython`. The scripts do one run before they count.
- The programs of `programs.py` must not change, or the figures can no longer be compared with the former ones: 3.34 times CPython's instructions on `4af8d7a`, 2.85 on `f033321` (geometric means).

## To find out what is slow, or large

What `docs/next-speed.md` was written from. All write under `.lake/speed` (`SPEED_DIR`); without arguments each says how it is used. `CPYTHON` as above.

| Tool | Answers |
| --- | --- |
| `samples.py` | Where the processor time of a long program goes, by kind of work or by function of the machine code, on any load. Needs gcc and binutils. |
| `objects.py` | What one turn of a statement costs: instructions, and which functions make its objects. |
| `tree.py` | The same for a program with a loop, by path: each function with what it calls. |
| `operations.py` | Some 30 operations in the shapes of large programs, in nanoseconds, against CPython. |
| `lxml_calls.py` | Small calls of an extension module, against CPython. Needs lxml in `.lake/speed/sites/lxml`. |
| `sizes.py` | Bytes of one object of each kind, against CPython. |
| `census/census.py` | What fills the memory of a running program. Needs gcc, g++ and nm. |
| `regex_fuzz.py` | Whether random regular expressions still give CPython's results. |

`tests/odoo/drive.sh` runs Odoo's server under `samples.py` or with a census at its end, and `tests/odoo/stacks.py` says which Python code takes its time.

## Files

`speed.py`: the steps and the report. `compare.py`: two binaries. `count.py`: the counter of instructions, and the folders. `programs.py`: the 64 programs. `apart.py`: what a long-running server does to the collector, not counted in the mean. `shim/alloc`: the programs that measure memory. `shim/nonumba`, `shim/extra`: what takes the place of `numba`, and of the native package that has no equivalent here, in the step `spec`.
