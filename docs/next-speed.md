# Speed and memory: what remains (24 December 2026)

**Before anything here: [priorities.md](priorities.md).** Speed comes last of six aims; the objects stay in Lean; it says what is allowed.

For whoever takes up this work: what each subject costs today, the idea, the files, the risk, what was tried. How the parts hold together and what must not be broken: `speed.md`. How to measure: the end of this page.

**Where things stand.** Geometric mean over the 64 programs, on a machine that does nothing else: 2.30 times CPython's instructions and 2.8 times its processor time on `e30da26` (25 December 2026; 2.32 and 2.9 on `5c54401`). Large programs are worse than the mean: Odoo's server 4 to 9 times, and 2.4 times the memory.

"CPython" is 3.12.13 with PGO and LTO. Figures were taken on a loaded machine (4 processors, load 5 to 20): ratios of time move by 20 % and more, shares and instructions do not. Gains are guesses made from profiles unless the text says "measured".

## What the final measure showed, to look at first

- Three programs took more instructions on `e30da26` than on `5c54401`: explained and corrected on 25 December (branch `claude/vitesse`); all three came with `c9c3b39`.
  - `bytes`, 6.4 %: `2aa2053` asks for room at each byte, which made the body of a loop a closure. The loop is a function now: 0.81 of the instructions of `5c54401`.
  - `groupby`, 4.8 %: `0b21ce6` reads the state again after each comparison, since a program may come back to the same `groupby`. The usual item skips it: 0.92 of `5c54401`.
  - `exec`, 5.6 %: not the program but its measure. `os.fork` counts the threads of the process, as CPython does (`1bfdecf`), and the parent's work between two forks is counted with each program: 30,750 instructions on `5c54401`, 35,350 now, for a program that does nothing. That is a fifth of `exec` (0.19 million) and 7 % of `bytes`.
  - Instructions of the smallest programs also depend on which programs ran before in the same process: `bytes` gives 0.500 or 0.511 million on one binary. Compare the same list of programs, or one at a time.
- Odoo Enterprise, `test_knowledge_article_commands_tour`: fails each time here and never with CPython, because the answers come in another order. Its cause is probably the time of one request: say which, by the log of both servers.
- `sign` of Enterprise maps 2,190 MB for a limit of 2,560: the group nearest to it. Take the number of threads and of objects at its peaks.

## The lot of the Mac (pull request 3)

[programme-vitesse-memoire.md](programme-vitesse-memoire.md) (in French) has its inventory, what it did and what it proposes next. Measured again on Linux AMD64, in instructions,
against `e30da26`: 0.978 for the mean of the 64 programs (0.86 of the time on macOS), from `gc.small` 0.73, `sort.key` 0.84, `str+=` 0.88 to `set` 1.018, `json.loads` 1.017,
`ast.parse` 1.013 and `strftime` 1.011, whose cause was not looked for (`json.loads` is at 0.38 of that since the lot below). `len`, `isinstance`, a call, a method, a slot and an attribute together: 10,189 → 6,987 instructions (0.69).

## After the order of ends (27 December)

`5bba825` lost against `a169d97` where values end often: `product` 1.043, `difflib` 1.023, `shuffle` 1.012 (instructions, without the profile). `hides` (`Release.lean`) takes about 110 instructions for a
small tuple, and was asked for good after one import through `importlib`. Asked only while the order can show (`watched`, `Value.lean`), the three are at 1.002 at most, the worst of the 64
is `decimal`, 1.009, the mean 0.992. A program that has an instance with `__del__` still pays.

## The second lot of the speed session (25 December)

In instructions against `824e4f9`, both without the profile of clang: 0.98 for the mean of the 64 programs, from `json.loads` 0.38 and `re.compile` 0.85 to `datetime` and `struct` 1.007.

| instructions | CPython | before | now |
| --- | --- | --- | --- |
| `n.get('name')`, lxml | | 22,550 | 9,113 |
| `n.getparent()` | | 20,680 | 9,329 |
| `for c in n: pass`, an element without children | 2,372 | 44,821 | 18,822 |
| the same, two children | 3,443 | 61,803 | 31,300 |

- Methods of C types with `Py_TPFLAGS_METHOD_DESCRIPTOR` are called with the object as first argument, no bound method made (`methDescr`, `plainMethod`); iterators of C by their slots (`nativeIter`, `nativeNext`); a `vectorcall` makes no object for each argument.
- `json`: the text is read as UTF-8 bytes; `json.loads` of a small text is still 4.4 times CPython: 53,564 instructions against 12,294, of which 24,757 in the reader (4,990 with CPython); `2.5` alone takes 47,630 (9,216).
- What is left for the children of an element: 97 objects for two of them. The views of C objects (`nativeFirst`: a new guard, new attributes and an entry in the table each time an object comes from C), and what is looked at before and after each call (`calmIn`, `calmOut`, `settleCells`).

One test that fails now and then, without this work and with it: `cycle` of `tests/capi`, at `40000 20` (MemoryError near a limit of addresses), 2 of 60 runs here on `e30da26` too. Not studied. (`thread_share` of `tests/conformance`, which could wait for ever, was a fault of the program: corrected in `07562f6`.)

With the profile, `d3d79fe` against `824e4f9`: 0.980 for the mean of the 64 programs, `json.loads` 0.376, `re.compile` 0.852; the worst is `lines`, 1.0105, the price of the test that knows objects of C in a loop.

Odoo, `render_public_asset` (`PHASES=blocks`), in seconds of processor time: 2.24 and 2.48 on `d3d79fe`, 2.49 on `824e4f9`, 0.60 with CPython. Shorter calls of lxml changed it little or not at all: to be profiled before anything else is written for it.

An empty program: 52 MB resident, of which 36 are pages of the executable, shared by all processes that run it, and 14.5 its own (CPython 12 and 4). Living blocks: 9.8 MB, of which 4.6 compiled code (`census.py`).

Since pull request 5, as its author measured: `y = x + 1; z = y` at the level of a module takes 1.042 times the instructions, the end of an object with `__del__` 1.033. Not looked at.

## The third lot of the speed session (26 December)

In instructions, one turn, without the profile of clang:

| | CPython | before | now |
| --- | --- | --- | --- |
| `e.attrib`, lxml | 748 | 7,926 | 5,079 |
| `'b' in e.attrib` | 1,270 | 13,759 | 9,302 |
| `d[0]`, an element of `lxml.html`: its class is chosen by a method in Python | 4,038 | 83,691 | 56,276 |
| `etree.Element('a', e.attrib)` | 18,740 | 93,741 | 61,736 |
| `html.fromstring('<div><p>x</p></div>')` | 89,771 | 880,353 | 756,674 |
| `etree.fromstring` of 800 characters with accents | 148,515 | 564,972 | 207,416 |
| `textwrap.dedent`, 200 lines | 2,924,335 | 5,376,130 | 1,363,728 |
| `M('abc')`, an empty subclass of `str` | 1,225 | 5,438 | 3,920 |

- The end of an object of C (`noteDead`) set the flag that signals, traces and the turn use, and the next statement did all that they need. The flag has a second value for it (`refsWait`, `onlyRefs` in `Value.lean`).
- The blocks of functions in Python and of their code objects keep their texts while they sleep (`codeRest`, `funcRest`); what fills a block is found by the kind of its value (`moreKind`), it went through five functions.
- Texts that are not ASCII were copied to C and back one character at a time in Lean, about 480 instructions for each.
- C code that asks an object of C for an attribute (`directGet`) or its truth (`directTrue`), and `in` and `bool()` in Python (`nativeHas`, `nativeTruth`), go to the slots of its type.
- `re`: a pattern that begins with `^` under `re.MULTILINE`, in a group or not, is tried at the beginning of lines only (`lineFrom`).
- A class whose `__init__` is the one of `object` does not call it where it has nothing to do.

The 64 programs hardly change, they use none of this: 0.9996 on the mean without the profile, from `bytes` 0.985 to `csv` 1.006. With the profile made again, 1.0014 against the second lot; five are more than 1 % above:
`gc.collect` 1.022, `gc.small` 1.015, `slice` 1.015, `csv` 1.014, `lru` 1.012. Without the profile this lot adds nothing to the first three and to `lru` (`gc.collect` 0.989): it is the code joined since the second lot (`gc.small` 1.009, `csv` 1.008) and what clang chooses with new counts. Odoo, `render_public_asset`, seconds of processor time, three runs each side by side, without the profile: 2.24 to 2.28 before, 2.06 to 2.15 now, 0.60 with CPython. Its profile is flat: a third is the C API, spread over lxml's calls; then calls 11 %, evaluation 9 %, compilation 7 %, generators 7 %, `re` 5 %.

What is left in the C API, by what one call takes: `iter(e.attrib)` 10 times CPython (a list made by C and read by Lean, `listIn`), a compiled XPath 10.8 (76,351: four functions of Lean called through their slots, 4,800 each, `PyDict_Contains` 3,800 each, `PyEval_RestoreThread` 4,400 each), `html.fromstring` 8.4. `tests/speed/tree.py` shows such paths.

Found on the way, not touched: a class whose `__new__` in Python was deleted says `B() takes no arguments`, CPython `object.__new__() takes exactly one argument (the type to instantiate)` (its slot stays the one of a class with `__new__`).

## The fourth lot of the speed session (26 December): memory of compiled code

Odoo's server (`tests/odoo/drive.sh`, all pages), resident MB, side by side:

| | before | now | CPython |
| --- | --- | --- | --- |
| ready | 384 | 331 | 191 |
| after all pages, code from the cache | 560 | 493 | 306 (older run) |
| after all pages, empty cache at the start | 602 | 492 | |

Living blocks 436 → about 365 MB, compiled code 187 → about 133. Packing the sources took 0.2 s at each start and 1 s at the first one; now the cache keeps them packed: ready after 12.0 s of processor with an empty cache (13.2 before the lot, 14.1 with it), and with a full one 5.9 and 5.5 s (5.4 and 5.95; 6.3 and 6.4). It takes 4 MB more, and the cache 63 MB in place of 50.
The 64 programs, instructions, without the profile: 0.997 on the mean, at most 1.009 (`pickle._dumps`), least 0.970 (`json.loads`). The code object, its bytecode and what `marshal` writes are the same (686 modules of the library).

- `Origin.source`: the source of a code object, which only bytecode, `marshal` and comparisons read, is packed (LZ77, `packText` in `Fast.lean`) after the first 4 MB: 38 → 16 MB. Not dropped, though the file has it: a file may have changed.
- What waits to be decoded kept the texts and constants of its module too, two fifths of the bytes (`Tree.decode`): 40.6 → 24.7 MB.
- One `Nm` for all occurrences of a name (`shareNm`), not only one text: 560,000 → 248,000 nodes.
- Code that was just compiled is read again from the bytes written for the cache (`Tree.again`). Nothing changes when nothing is written: `-B`, no cache, a source that warns.
- `census.py` says which texts are held several times: rows of the database, names of files; nothing to win there.

What is left there: the tree of the functions that ran (19 MB), the bytes that wait (25), `CodeInfo` and its lists (19). Then come dicts and instances, 87 MB: see "Memory", 4 and 5.

## The fifth lot of the speed session (26 December): dicts in columns, keys shared by instances

Row 12 of the table below, and points 4 and 5 of "Memory". In [priorities.md](priorities.md) it is line 6 (speed and memory), by "fewer allocations that serve nothing" and "reuse of a structure whose uniqueness is established".

A dict had an object for each entry. It has now three arrays, all of Lean: values, keys, and bytes with the table and the hashes (`Dict` in `VM/Value.lean`). Several dicts may have the same array of keys and the same bytes: a dict looks no further than its own values. **Nobody writes into an array that several dicts have**: who adds or erases something else gets its own. So a dict is a value like any other, and sharing cannot be seen.

Everything but the search of a name, and the writing of the table, is written in Lean: C stands where it stood before, with two reads of bytes more (`widthPrim`, `hashPrim`). A first version had 24 pieces of C more, for adding, sharing and comparing: they are gone.

Keys are shared in four ways, each a cache; what is wrong in one of them costs time, never a result, for each key is compared before it is taken (`nextIs`):

- `ClassData.keys`: what the instances of a class got last, in its order. A new instance begins with it (`newAttrsOf`, `putAttr`, `learn`).
- `Dict.shapes`: what a dict display, the keywords of `**`, an object of JSON or of pickle had last.
- `Dict.known`: by a number made of the hashes, for the dicts of `update`, and instances that left the keys of their class (deleted an attribute, got them in another order).
- `Dict.copy`.

Only texts are shared, 30 at most, 4 at least in `known`, where neither an `OrderedDict` nor a dict that C code has a block for takes part: `PyDict_Next` gave addresses of its keys, which must stay good (`tests/capi/firm.c`, which ended with a segmentation fault before that). For the same reason a dict gets the very key that C code puts into it (`pushOwn`).

Measured (742227f joined with 1019404 and 1a7a196, without and with; the profile was not used; instructions for the programs, three runs for Odoo):

| | before | now |
| --- | --- | --- |
| bytes for an instance with 6 attributes, for a dict of 3 | 597, 189 | 277, 111 |
| Odoo's server after all pages, MB | 502, 503, 504 | 485, 489, 485 |
| processor time of its last phase, s | 6.79, 6.40, 6.28 | 5.98, 5.95, 5.99 (another hour) |
| 64 programs, mean | 1 | 0.997 |
| the start of the interpreter | 41.4 M instructions | 44.2 |

A prototype with 24 more pieces of C gave 27 MB instead of 17, on the state of the morning; the difference was the room left in arrays and the names that `o.__dict__.pop(…)` erased. Both are done here (`pushTight`, `eraseAt`), as far as Lean goes: it cannot cut an array to its size without copying it.

- **A key is taken from another dict only if it is the very same object** (`sameStr`): a program can ask which one a dict has, with `is`. This is an action, so `push` and `setStr`, which are functions, never do it: only `putAttr`, `dictSet`, `dictFill` and `Dict.putStr` do. This costs nothing on Odoo: the names of attributes and the constants of code are one object each.
- An erased entry of a small dict keeps its key: to write there would copy an array that others have. Odoo does this for each field.
- Programs above 1.01: `json.dumps` 1.064, a class that is made 1.049, an enum 1.030, `pickle._loads`, `deepcopy`, `difflib` 1.016, `random`, `inspect` 1.013, a dataclass 1.012. A small dict made for a moment has three blocks to begin with, and an entry is read in two arrays. Below 0.99: `pickle.loads` 0.84, `ast.parse` 0.87, `json.loads` 0.93, `pickle.dumps` 0.94, the small collections 0.95, `lru_cache` 0.98.
- What a dict asks for when it grows is three pieces, each with a time of its own (`dictGrowth`): counted as one, the program stopped at some limits of memory in place of `MemoryError` (`tests/conformance/memory_calls`).
- Tried and left: adding a key in place to arrays that others have, which look at their own part only. As fast, and not one byte better; but what a value is would have changed under those who hold it.
- What is left there: keys of 1 to 3 names in plain dicts (4 MB on Odoo's server), room not filled in the arrays (5 MB).

## Two pieces of C written in Lean (26 December)
Line 2 of [priorities.md](priorities.md): what runs is what is written, and it can be reasoned about. The limit was 10 % of what each does.
- **The reader of JSON** (`Lib/Json.lean`): six expressions of C are gone, that read bytes, spaces, digits, runs of a string. `past` goes through a text and ends (`termination_by`), every byte that is read is
  proved to be in the text (`below`). `json.loads` in instructions, against the C: a small object 1.012, rows 1.035, long strings 1.08, escapes 1.02, indented 1.01, integers 1.01. A position is an offset in the text itself: with
  its bytes in an array, each call of `raw_decode(s, i)` in a loop would copy the whole text. 40,000 texts drawn at random, whole and broken, give what CPython gives: values, messages, places.
- **The packing of sources** (`Pack`, `Fast.lean`): two expressions of C and their static tables are gone. The first compilation of 705 files of CPython's library, with nothing in the cache, takes 1.06 of the instructions (1.12 as first
  written: a pair and a structure made for each byte); the bytes are the same ones in all 717 files that the cache got. `marshal.dumps` of 20 modules whose sources are packed: 1.05.
- Not done: a proof that `unpackText (packText s) = s`. The functions are `partial`, which says nothing to the kernel; `LeanPythonTest/Packed.lean` tries it on texts.

## lzma and zlib nearer to CPython (26 December)
Lines 2 and 6. All in Lean, and one expression of C less (`matchLenPrim`). Same bytes as CPython: 700 compressions with lzma (presets, the five finders, both modes, small dictionaries, in pieces) and 1,500 with zlib (levels, strategies,
windows, dictionaries, flushes), drawn at random. Instructions, the start of the interpreter (about 130 M) included:

| | before | now | CPython |
|---|---|---|---|
| `lzma.compress`, 200 KB of Python, preset 6 | 2,550 M | 1,539 M | 349 M |
| `lzma.compress`, 2 MB of zeros | 4,945 M (in the middle of the work) | 2,241 M | 370 M |
| `zlib.compress`, 1 MB of Python, level 6 | 1,117 M | 836 M | 222 M |

- **Places are machine words** (`byteU`, `get32`, `getU`, `setU` in `Zlib.lean`), tried against the size at each read, with the proof (`inside`): no branch for large integers.
- **Eight bytes at a time** (`word`, `sameWords`): eight reads proved to be in the text, put together with shifts; clang makes one read of them. This took the place of the C in zlib, for 1.05 of the instructions.
- **An encoder is changed where it is** (`Enc.write`): Lean uses the memory of a structure again only if nothing branches between where it is taken apart and where it is put together. Elsewhere sixteen fields were counted and copied for each byte.
- A match that was found is one number (`pair`), not an object.
- **No table made when the interpreter starts**: a `def` that is a value is filled at each start, used or not. One of 8,192 bytes cost 2.5 M instructions to every program; `USize.log2` in its place costs lzma 3 %.
- What is left: `Plan` (the choice among the ways, `allReps`, `step`, `three`) still counts in `Nat`; `slideU` goes through arrays of `Nat`, where zlib has 16 bits; decompression takes 2 to 3 times CPython's time.

## The order of finalizers (26 December), what it costs
`VM/Order.lean`; the reasons are in [runtime.md](runtime.md). Nothing without at least two objects with a finalizer among the garbage. 200,000 instances with `__del__` in cycles: 0.4 s for 0.29. **A cycle with few finalizers and very many other objects**, such as an asyncio loop dropped with 100,000 calls waiting: 1.6 µs a call for 1.1. The search notes what everything leads to that the owners lead to. The remedy, not written: walk from each owner to the next ones and note only these, and take the way of today when that visits too much.

## Known, and left (26 December)
- `contextvars.copy_context()` copies the variables: `v.set(i)` and a copy take 0.6 µs up to 160 variables, 16 at 10,240 (CPython: 0.3, a tree that both share).
- `del b[:1]` on a bytearray moves the rest: 64,000 times on 64,000 bytes, 29 ms (CPython: 2). An array of bytes of Lean cannot begin later; 75 places read a bytearray.
- A `bytes` given to C is copied once (`Capi`): the whole of gevent's `test_sendall_timeout` takes 0.30 s, 0.45 before the block came in pages of 2 MB (`widePages`), and fails for this (0.21 allowed).


## What the start of the interpreter filled for nothing (26 December)
`leanPython -c 0`: 67.9 M instructions, now 53.0 (CPython: 32.4). A `def` that is a value is computed at each start, whether the program uses it or not. Found with callgrind, by what `lean_obj_once_cold` and the initializers of modules call.
- The constants of SHA-2, found again as roots of prime numbers each time (7 M): written out, and `#guard` checks them against the roots when the file is compiled.
- Texts cut with `splitOn`, which goes character by character (5 M): `pieces` and `beforeLast` (`VM/Pieces.lean`) go byte by byte; `LeanPythonTest/Pieces.lean` compares them with `splitOn`.
- Tables that few programs need (`cmath`, the codes of sqlite, the fixed blocks of zlib, `--help`): a `Thunk`, or a function. What is kept: the value of the expression; it is made at the first use and never ends.
- What is left: importing `site`, 22 M; classes and functions put in place, about 15; the nodes of `ast` 1.5; `Dec.pows` 0.4.

## hypothesis, looked at (26 December)
An example takes about 5 times CPython's time (lists of integers: 1.66 ms for 0.34; 6.179.0, with its native module). Nothing stands out: 14 M instructions an example, attributes 7.5 %, `evalB` 6 %, making and freeing objects about 15 %,
and then functions of 2 % and less. It is the ordinary price of Python code here, not a fault of one thing. Two small ones: the order of finalizers (`Order.walk`, `survived`), and the state of `random`, copied as 625 numbers at each
`getstate` and `setstate`: 1 to 3 % each.

## Where the work stopped (26 December), and what could come next
None of these is begun. Largest for a program first.
- ~~`json.dumps` and a class that is made: 1.05 of what they cost before the dicts in columns~~: 0.81 and 0.97 of that since (26 December). The text of `json.dumps` goes from one step to the next, which adds to it in place; before, each piece went through a cell. A class with one base takes the MRO of the base (`mro_implementation` does the same). A class that is made takes 20,526 instructions, CPython 50,437.
- Attribute search (`mroStr`, `ownStr`, `dictStr`): about 12 % of Odoo's server. It is also the first line of hypothesis.
- `lzma`: `Plan` in machine words. `zlib`: the tables of places in 16 bits.
- The start: `site`, 22 M instructions of 50 (54.4 before 26 December: three numbers of `sys.float_info` were made from their texts at each start, 0.7 M each, and the names of all modules were cut to find the hidden ones). CPython: 32.4 in all.
- A million objects at once, looked at on 26 December: a list of instances takes 0.33 s with `__slots__` and 0.27 with a dict (CPython 0.27 and 0.31). Only instances of a class derived from `list`, one in the other, are slow (1.3 s, section 11), and that is the pace of the collector.
- The order of finalizers with very many other objects (above), and the proof of `unpackText (packText s) = s`.

## In order

| | Subject | Expected gain | Work | Risk |
| --- | --- | --- | --- | --- |
| 1 | ~~Memory: a body keeps only its own codes~~ | done (pull request 3): Odoo's shell on macOS 241 → 193 MB; Odoo's server on Linux to be measured | | |
| 2 | ~~Cython methods called without a bound method~~ | done: `n.get` and `n.getparent` 0.4 to 0.45 times the instructions; views of C objects are what is left | medium | medium |
| 3 | ~~Records: `C(…)` with `__slots__`, `__new__`, `__init__`~~ | done (26 December), section 3 to 5; the frame of a call is what is left | | |
| 4 | ~~Table of the MRO keeps the value~~ | tried on 26 December, not taken: 1.3 % of Odoo, not 4 to 5 (section 3 to 5) | | |
| 5 | ~~Frames used again~~ | done (pull request 3): simple calls, attributes and `len` 0.69 times the instructions, −0.02 on the mean of the 64 programs on Linux | | |
| 6 | ~~Source text, names, bytes that wait~~ | done (fourth lot): Odoo's server 560 → 493 MB | | |
| 7 | ~~`re.compile`: nodes at the first search~~ | done: 0.85; the rest is Python code (section 7) | | |
| 8 | Small iterators (`filter`, `map`, `combinations` begun), `struct`, sets in one step of C | 1.5 to 3 times on each | small, one by one | low |
| 9 | Generators | at most their share of Odoo, 4 to 5 % | medium | medium |
| 10 | Numbers: `fractions`, subclasses of `int` and `float` | `math` test_sumprod_stress is 8 to 12 times CPython | medium | low |
| 11 | Collections in a program that starts | at most their share of first pages, 7 to 11 % | not studied | |
| 12 | ~~Instances with keys shared by the class~~ | done (fifth lot): 503 → 486 MB for Odoo's server | | |
| 13 | The test of the stack: its first part in a function of its own | about 30 instructions for each call | small | low |
| 14 | The profile: clang told what the program does | done: 0.88 of the time; to be made again before each version | 10 minutes | low |

## 1. The server of Odoo
Processor seconds of the Python process (`tests/odoo/drive.sh`, 34 applications; PostgreSQL not counted). The first two columns were taken side by side before the last lot, the third is the last lot, an hour later, on a busier machine: compare shares, not seconds.

| | CPython | before | now |
| --- | --- | --- | --- |
| 153 windows opened (`get_views`) | 9.6 | 69.7 | 54.7 |
| the JavaScript bundle | 5.8 | 37.4 | 10.4 |
| 12 pages of the site, first time | 5.5 | 26.8 | 29.4 |
| the same, three times | 5.7 | 36.9 | 39.8 |
| memory at the end, MB (2^20) | 306 | 797 | 737 |

Where the time goes now, in % (`samples.py kinds`):

| | windows | JavaScript | pages, first | pages, again |
| --- | --- | --- | --- | --- |
| C API, extension modules (lxml, psycopg2) | 17 | 18 | 25 | 9 |
| calls of functions | 15 | 11 | 10 | 16 |
| evaluation itself | 14 | 6 | 11 | 16 |
| attributes: search along the MRO | 10 | 3 | 7 | 11 |
| attributes: descriptors, properties, slots | 9 | 3 | 7 | 10 |
| dicts, sets, comparisons | 7 | 5 | 7 | 9 |
| instances | 7 | 2 | 5 | 8 |
| objects made, freed, counted (not under the others) | 5 | 2 | 4 | 6 |
| generators | 4 | 4 | 4 | 5 |
| regular expressions | 1 | 40 | 2 | 1 |
| garbage collector | 0 | 0 | 7 | 0 |

The profile is flat: no single cause is left, nearly every part of Odoo is 5 to 9 times slower than with CPython (`stacks.py … parts`: `Field.__get__` 6 times, `ormcache.lookup` 9, `_postprocess_view` 11, which is lxml). Subjects 2, 3, 4, 5, 9 are its largest parts. Good first targets seen by function: `SQL.__new__` and `LiteralSQL.__init__` (`odoo/tools/sql.py`, 6 % of the windows, 6 to 10 times), `BaseModel.__init__`.

**A request to profile first**: `ir.ui.view/render_public_asset` for the panel of blocks of the website editor, the first time in a process: 5.5 s of Python against 0.83 with CPython, 6.6 times (one run of each; its 259 SQL requests take 0.37 s against 0.20). A step of Odoo's own test `test_snippet_translation` waits 10 s for it at most and takes 6.9 to 7.9 s here (CPython: 1.2 to 1.4), so that the test passes alone, three times of three, and can fail on a busy machine. Not profiled yet; the figures are in `tests/odoo/results/snippet-translation.txt` of the branch `claude/mesure-odoo`.

**What the collector has to do with it** (`34b8a42`, the same method in one process, 51 requests, processor time; `tests/odoo/results/gc-share.txt`): with 505 MB alive, 3.2 and 3.3 s with the collector, 3.35 and 3.36 without: nothing. With 1,324 MB alive, 5.0 and 4.5 s with it, 2.98 and 3.00 without: each run holds one collection, of 1.5 to 2.1 s. CPython takes 0.6 s in all cases. This overstates what a server pays: the program calls `gc.collect()` before each run, which brings the next collection forward, and holds its records in the dict of a shell, which is read again each time (only what a module, a class or another settled object holds is set aside). Measured again without that call and with the records in a module (`gc-share2.txt`): one run of ten holds a collection, of 2 s, about 5 % of the time in all; the method takes 3.5 to 4.2 s, 0.72 to 0.80 with CPython. A collection of 2 s within a step of 10 can still make a test fail. What is left: a collection must not come so soon after a call of `gc.collect()`; what a running function or a shell holds can be set aside too (360 to 540 ms for 500,000 records, 20 to 25 when a module holds them); an assignment to `__class__`, which `werkzeug` makes for some answers, must not undo it all (`wt/systeme-ancres`). And the method itself takes five times CPython's time without any collection.

**A second one**: `website/get_new_page_templates`, the panel of templates for a new page: 6.3 to 7.9 s at the first calls within the whole group `website`, against 0.6 to 0.9 with CPython; two of them at once made `test_website_seo_notification` miss its 10 s. The first request takes 9 to 10 s instead of 5.5 in a server that has served for half an hour: whether the collector is the cause, on a heap of more than 1 GB, is being measured.

Single operations in Odoo's shapes, instructions of one turn (26 December, without the profile):

| | CPython | before | now |
| --- | --- | --- | --- |
| `not record` (`__bool__` that calls `bool(self._ids)`) | 968 | 4,848 | 2,638 |
| `property(attrgetter('_ids'))` | 648 | 6,513 | 5,428 |
| `weak_key_dict[k]` | 1,758 | 21,073 | 14,139 |
| `weakref.ref(o)`, which has one already; `hash` of it | 1,100; 549 | 8,692; 5,751 | 4,774; 2,880 |
| `Mapping.get` | 1,051 | 4,705 | 4,227 |
| `Markup('abc')` | 3,012 | 13,030 | 8,638 |

What is left of `Mapping.get` and `Markup` is calls, with no part that stands out. `sys._getframe` followed 40 levels (4,141 ns and 53,327) was looked at and left: each `f_back` searches the frame again from the top (`initCode`, `Objects.lean`), as the frame of a generator that runs has another caller than the one it was stored with; a plain function would not need it, but a greenlet that goes on elsewhere was not looked at.

## 2. Small calls of C extensions
Today, in µs for one node (`lxml_calls.py`), CPython and us: `iter` 0.03 and 0.9, `children` 0.26 and 9.2, `get` 0.16 and 3.0, `getparent` 0.04 and 2.8, `tag` 0.03 and 0.25, `text` 0.09 and 0.6, `set` 0.7 and 5.5, `xpath` 29 and 157, make and move 2.7 and 26.5. psycopg2: `description` 0.22 and 1.6, `execute` 21 and 43. In instructions: `iter` 4,526 a node (1 passage from Python to C, 15 objects made), `getparent` 15,065 (3 passages, 50 objects), `get` 19,196 (3 passages, 58 objects). No function dominates: the number of objects has to go down.
- **Done** (25 December): `Py_TPFLAGS_METHOD_DESCRIPTOR` is read, and Cython's functions get `self` as first argument, for all Cython extensions. The figures above are older: see the second lot.
- Then: `PyObject_GetAttr` with a name that is an object already; `PyObject_HasAttr`, `_PyObject_LookupAttr` through `classHas`/`cMethod`; `PyLong_FromUnicodeObject` through `decimalPrim`; for `iter`, the closures of `methodOf` (`Capi/Descr.lean`).
- An empty call to C: 0.59 µs against 0.05, measured before several lots, to be taken again (`callC`, `calmIn`, `calmOut` in `Capi/Core.lean`).
- The same on 27 December, `600c0a8`, nothing else on the machine: `gevent.sleep(0)` 1.5 and 20 µs, a change of greenlet 0.55 and 6.0. The profile of the change is flat: the blocks of values and frames that end with each call of C (`poolDrop`, `dealloc`: about a third), the state that each stack has of its own (`stackMoved`), allocation. Not touched: who ends when is what this code is about, and there is no single cause to take away.
- gevent and greenlet, in µs of processor time, CPython first (own time of one greenlet, the collector off; 25 December, on a loaded machine): `gevent.sleep(0)` 2 and 33; a greenlet of greenlet started, left and ended by `throw` 20 and 45; `gevent.spawn(int).get()` 8 and 165; a greenlet killed while it sleeps 50 and 510; `gevent.Timeout` that expires 85 and 295. `sleep(0)` is two changes of stack and a few calls between Cython and Lean, and nothing else: begin there. (That killed greenlets stayed for a while, and made the collector slower, was another fault: `poolSweep` in `Capi/Core.lean`.)
- Instances of a class based on a class in C: 24 µs against 1.5 (a subclass of `greenlet`: 12.7 against 0.33). Not profiled.
- **Do not undo**: `callDef` holds a second reference on each argument (else `PyTuple_SetItem` and `PySet_Add` change the original); each way from C to C asks `stackLow` (else nested tuples made by C overflow the stack of a thread); the kept answer of `PyDict_GetItem` is not valid when comparing a key runs Python code. Three shortcuts were wrong there. Read `Capi/README.md` first.

## 3 to 5. Records, attributes, calls
Instructions of one turn (`compare.py CPYTHON BIN -c …`):

| | CPython | here | times |
| --- | --- | --- | --- |
| `f(1)` | 839 | 2,075 | 2.5 |
| `o.m()` | 777 | 2,146 | 2.8 |
| `o.a`, 10 times | 1,930 | 6,380 | 3.3 |
| `A(1, 2, 3)`, three attributes set in `__init__` | 2,201 | 6,873 | 3.1 |
| the same with `__slots__` | 2,019 | 7,039 | 3.5 |
| `d[k, 2]` | 1,146 | 3,698 | 3.2 |
| `with c: pass`, methods written in Python | 2,284 | 5,488 | 2.4 |
| `raise` and `except` in a function | 2,485 | 6,196 | 2.5 |
| `weakref.ref(o)` | 1,387 | 8,037 | 5.8 |

- **Instances and the calls around them** (26 December). Instructions of one turn (a loop of 5,000 turns less one of 1,000, valgrind, without the profile):

  | | CPython | before | now |
  | --- | --- | --- | --- |
  | `C(1, 2)`, two `__slots__` set in `__init__` | 1,652 | 5,034 | 4,555 |
  | the same, with `__new__(cls, *a, **kw)` that calls `super().__new__(cls)` | 3,827 | 12,609 | 10,313 |
  | `__new__` alone, with `super().__new__(cls)` | 2,367 | 11,165 | 6,735 |
  | a metaclass whose `__call__` calls `super().__call__` | 3,080 | 13,340 | 8,781 |
  | `not record`, whose `__bool__` calls `bool(self._ids)` | 968 | 4,848 | 2,638 |
  | `bool(x)`; `type(x)` | 410; 363 | 3,092; 1,208 | 883; 785 |
  | `C.x`; `C.__name__`; `C.m(1)` | 296; 415; 571 | 1,119; 1,452; 2,067 | 821; 1,079; 1,770 |
  | `f(1)` with two defaults left out; `f(*a)` | 611; 791 | 2,156; 2,876 | 1,633; 2,254 |
  | `o.m(k=1)` | 731 | 3,857 | 2,864 |

  How: `callFuncB` takes the short way for every function that `plainCall` allows, also with stars, defaults, keywords and cells (`bindArgs` puts the arguments in their places); `instantiate` calls a Python `__new__` and `__init__` that way; `super()` with a class for its object finds the method without making a bound one (`superOfCls`); an attribute of a class is read by `fetchCls` when its metaclass has no data descriptor of that name; an instance has the room of its `__slots__` from the start (`newSlotsOf`). Nothing is kept from one call to the next, so nothing can be out of date. Odoo's server, processor seconds of the pages after the start, three runs by turns: 107.0 before, 103.4 after; measured again with all that was done that day (points 3 to 5 of the list too): 104.5 before, 104.0 after. So nothing that can be measured was gained on Odoo: these operations are too small a part of it. Same memory (2 to 4 MB more, within what two runs differ by). The 64 programs: 0.996 on the mean, at most 1.007 (`split.join`), least 0.937 (`enum`).
  Tried and left aside: putting named arguments straight into the places of the frame, 60 lines for 3 to 7 % of such a call.
- **Search along the MRO** (`attrOp`, table in `Value.lean`): the table holds the cell of the dict and the place of the name, and reads the value again each time. **That it keeps the value itself was written, measured and left aside** (26 December): the function went from 8.0 to 6.7 % of 8,200 samples of Odoo's server, the processor seconds of its phases did not move beyond their noise (4 %), the mean of the 64 programs stayed at 1.0000. Against that, whoever writes into the dict of a class, from Lean, from C or in the collector, would have to void the table *before* the old value goes, and one who forgets reads freed memory: too much for 1.3 %. What was learnt, counted on the whole run (101 million searches): the table answers 96 % of them, the others go through 4.3 classes each; 68 of the 101 million ask a class alone (`mroStr`), 26 an instance (`ownStr`). No caller stands out (the first has 0.3 % of the samples), and within the function the reads of the line itself, of the class and of the dict of the instance are what is left. So attributes are no longer a subject of their own: what remains is to search less often, one operation at a time (section 3).
- **Frames** (`callFuncB`, `callFuncS`, `runBody`, `genGo` in `Eval.lean`): a call makes 5 objects, of which `Frame`, its `Cell` and its `Array` could serve the next call when nobody else holds them. Touches tracing, generators, finalizers and the order in which variables are released (`lightEnd`). Nothing begun. Agree with whoever works on the language.
- `f(1, 2, d=3)` with `*c, **k`: 789 ns against 117.
- **`d.get(k)` with a key that is no text** (`dictGetR`, `Ops.lean`): an `__eq__` may change the dict meanwhile, so it looks among the usual keys first (`findFast`) and then once more, in the dict of the cell, when it has to ask (`findIn`). For classes used as keys that is two searches: `copy.deepcopy` takes 1.5 % more instructions than before this correction.

**13.** **The test of the stack** (`stackLowOp`, `VM/Obj.lean`), about 30 instructions for each call, and since the lot on nested values for each item of `map`, `filter`, `zip`, `enumerate` and the like (`askRoom`). Its first part, which finds the limits of the thread, runs once in each thread, but it makes the whole function save registers and reserve room every time: put it in a function of its own. All calls would gain. The lot cost 0.27% on average (64 programs of `tests/speed`, instructions, against `802f330`); above 1%: lines 2.2%, product 2.1%, groupby 2.0%, enum and ast.parse 1.7%, fstring 1.4%, chain and matmul 1.2%.

## 6 and 12. Memory
Odoo's server after the pages above, 836 MB (10^6) before the last lot; 748 MB after a restart, when code comes from the cache. Of its 516 MB of living blocks (second census):

| | MB | |
| --- | --- | --- |
| compiled code | 275 | CPython: about 60 |
| instances | 51 | a field of Odoo: 1.3 KB with 14 attributes |
| dicts, with those of modules | 46 | |
| texts outside code | 42 | |
| functions, classes, tuples, lists, others | 58 | |
| not identified | 43 | 21 are two copies of a bundle of JavaScript |

Beside them: 75 MB of room in the pages of mimalloc (it follows the living blocks), 97 MB in the heaps of malloc, about 60 of files. Of those 97: 34 free between blocks, 23 for views that C has of 184,000 objects, of which 171,000 sleep, 17 for the two tables of these views, 9 for the collector's table.

Compiled code: 64 lists of codes, one for each decoded body, of which 45 never filled; 40 bytes of modules not decoded to the end; 38 source texts; 26 trees; 45 names and short texts, of which 35 are there already; 12 nodes of names (481,000, of which 134,000 differ).

1. **Each body keeps only the codes that it refers to**, not the list of its whole module (`Tree.decode`, `codeAt`): −64 MB on a server that was restarted, −42 when everything has just been compiled. No change of speed. First thing to do.
2. **Names and short texts shared by all code** when it is decoded: done, the texts in pull request 3, their nodes in the fourth lot.
3. **Source text**: packed, 38 → 16 MB (fourth lot).
4. **Instances with keys that belong to the class**: done, fifth lot.
5. **Dicts without an object for each entry**: done, fifth lot.
6. **Views of sleeping objects given back sooner**: done in `a0f324c`. `sweepSleepers` goes through the table of these views, not through the heap, at each full collection, at another one when a quarter of them are new, and when there are twice as many as were left the last time (20,000 at least); the table gets smaller, and free memory goes back to the system. What it brought to Odoo's server was not measured again.
7. **Programs that go on after `MemoryError` under a limit of addresses** (`tests/packages/limit.py`, 60 cases): 47 on `c38151e`, 41 on `69fc463`, and no segmentation fault any more, where 11 of the 19 bad ones were. The 13 others end with `INTERNAL PANIC: out of memory`, or `lxml` with an `XMLSyntaxError`: `numpy` 100000/20 and 300000/20, `lxml` 20000/20 and 100000/20, `pillow` 100000/50 and 300000/50, `pandas` 20000/20, 100000/20, 300000/20 and 300000/50, `psycopg2` 300000/20, /50 and /100 (objects alive / MB left). The cases that fail change a little from run to run. Where a stack was read, all that was kept aside (`keepAside`) had been used up by a program that catches the exception and frees nothing: the search of a collection has no room, and the next allocation, whatever it is, ends the process. Tried: raising the exception again at each statement until a part is back, 53 cases in place of 52 on the same binary, not kept. To look at: room for that search kept apart from the rest. Beside it, the addresses that a million objects of C need: `test_capi.test_misc`'s `test_trashcan_python_class2` passes under 1,150 MB on `5c54401`, 1,280 on `c9c3b39`, 1,320 on `e30da26`, and CPython asks for about 500; the same objects without C did not change (549 MB). Below, it ends in `MyList_new` of `_testcapi`, which does not look at what `tp_new` gave (CPython 3.12.16 ends there too, under 300 and 400 MB).

Bytes for one object, CPython and us (`sizes.py`): instance with 5 attributes 112 and 419, dict of 5 193 and 325, of 20 474 and 1,363, slots 5 80 and 184, weak reference 80 and 407, empty class 2,346 and 1,154; tuples, lists, numbers, short texts: the same or less. Compiled code: 80 bytes a line, 365 before functions are called, 914 when all have been. The weak reference is the only small object that is much larger: worth a look for programs that make many.

Done: positions of 4 bytes in dicts (−12 MB). **Tried and rejected**: a table of twice the entries instead of three times gains nothing, as tables grow by doubling, and a dict one key short of the limit would get a new table for each key that comes and goes.

## 7. Regular expressions
Matching is done (`Lib/SreMatch.lean`): 0.03 to 0.08 of the former instructions. The nodes and their tables of 256 bytes are made at the first search (`Pat.later`), after a walk in `compile` that raises "invalid SRE code".
Then the whole of compiling: 3.4 million instructions against 0.58 for a usual pattern (5.9 times), 870 µs against 159. It is Python code (`re/_parser.py`, `_compiler.py`) made of small methods, attributes and lists: it follows subjects 3 to 5.
Whoever changes the matcher runs `tests/speed/regex_fuzz.py` with several seeds, beside `test_re`: it found a fault that no test showed (a message on stderr, right results).

## 8 and 9. Iterators, struct, sets, generators
Instructions of one turn, 20 items if nothing else is said:

| | CPython | here | times |
| --- | --- | --- | --- |
| `list(combinations(a, 2))`, 6 items | 6,289 | 35,285 | 5.6 |
| `list(filter(None, a))` | 4,055 | 17,425 | 4.3 |
| `list(map(f, a))`, `f` in Python | 11,529 | 36,485 | 3.2 |
| `groupby`, 5 groups, each made a list | 15,264 | 81,269 | 5.3 |
| a generator used up, 10 values | 6,566 | 34,550 | 5.3 |
| `{x + 1 for x in a}` | 7,992 | 39,860 | 5.0 |
| `list(pairwise(a))` | 7,595 | 32,456 | 4.3 |
| `list(zip(a, a))` | 8,709 | 28,649 | 3.3 |
| `[x + 1 for x in a]` | 5,406 | 16,597 | 3.1 |
| `struct.pack('<ihs', …)` | 1,375 | 4,020 | 2.9 |
| `struct.unpack('<ihs', …)` | 1,498 | 3,238 | 2.2 |

- In one step of C today (`iterStep`, `Code.lean`): lists, tuples, texts, `range`, dicts, sets, `enumerate`, `zip`, `chain`. `filter`, `map`, `combinations` and `permutations` are shorter since 25 December but still in Lean; `groupby` and `pairwise` (`Lib/Itertools.lean`) were not touched. These steps answer for exact built-in types only, and leave all else to the general code before anything is changed.
- `@[export]` functions cannot have borrowed parameters: export a copy that owns them, and count a reference in the C text before the call.
- A set comprehension costs 1,160 instructions an item more than a list, which CPython does with 130: look at `PSet` and its hashes.
- A generator: 3,500 instructions a value against 660. `genGo`, `genRun`, `genLight` in `Eval.lean`; up to 12 objects a value on 23 December. Done: the end of generators that are used up (`lightEnd`).
- Generators one inside the other: a value of the innermost goes through every level, in CPython too, but a level costs 1,174 instructions here against 141 with `yield from`, and 1,630 against 183 with a `for` that yields again. `test_json`'s `test_highly_nested_objects_encoding`, 20,000 levels, takes minutes instead of 3 to 11 s for it, on Linux and on macOS. To begin with: let `yield from` ask the innermost generator directly while nothing else watches (no tracing, no exception thrown in), and keep the chain for tracebacks.
- `struct` (`Lib/Struct.lean`): numbers are read and written in place now (0.62 of the instructions). Look at what is left with `objects.py -f` before writing anything.

## 10. Numbers
`test_math` test_sumprod_stress: 486 s against 58, later more than 400 s without an end on a loaded machine. It is made of `Fraction`, `Decimal`, and subclasses of `int` and `float`. Not profiled. `fractions` is Python code: calls and instances again; subclasses of `int` and `float` go through the general operators (`Ops.lean`), where exact types have their own way.
In instructions, CPython and here: `Fraction + Fraction` 5,504 and 27,117 (4.9 times); `Decimal * Decimal` 1,186 and 5,322 (4.5); `a + a` for a subclass of `float` 807 and 4,243 (5.3); `math.comb(50, 20)` 993 and 12,936 (13.0): CPython has tables and small products for results under 64 bits.

## 11. Programs that start, and others not studied enough
- First collection of a program that has loaded `asyncio`, `unittest`, `json`: 111 ms against 25, the next ones 1.6 against 10. 7 % of Odoo's first pages, 11 % of the very first. `pace` in `Obj.lean` says when, `Gc.lean` how.
- A second interpreter: 0.5 s against 0.15. Each imports everything again.
- A program that only builds (2^20 instances of a class derived from `list`, one in the other; 25 December): 1.3 s with two collections, 0.8 with none, 0.9 on `5c54401`, which made one. The second one comes at 256 MB (`bulky`) and takes 0.45 s for 1.5 million new cells. Memory: 361 MB at most against 320 without collections and 477 for CPython; the 542 often quoted are addresses (`VmPeak`), of which the search reserves 190 and touches about 100, for that time only; the table of anchors keeps 25.
- Done (27 December): `extend` comes first, and the three passes are about what it does not reach; a big list that grew at its end is recognised by going through it once beside the table (`sameOrder`), without a set of pairs whose places are all over the memory. 4 million such instances in one list: 5.3 s before, 3.5 now, 3.6 and 1.6 when the program does it again (CPython 2.5); 6 million lists 2.0 and 1.3. No gain for a dict of dicts of 3 million. Not first when owners were made since the last search, nor when it leads to one without a place among those found alive (`noPlace`): the order of finalizers would change. `gc.collect` pays 1 % of instructions (0.7 more than before): the walk goes in depth, so that the items of a list keep their order.
- To put the second collection off because the first found nothing: not measured, and not advised. A server whose heap is built finds nothing either, and would then grow to twice its size and 256 MB before the next one, in place of a quarter more and 64.
- Near a limit of addresses, 300,000 lists that C holds (a limit some MB above what the process has): `434720a` needs 26 MB for all of 5 runs, `3e7e41d` 25; with `LEANPYTHON_GCCHECK=1` 52 against 48. Cause not found; that `anchor` is not tried again near a limit changed nothing there.
- `LEANPYTHON_GCCHECK=1` may stop with 99 ("is no object") for nothing once `malloc` has no more: a text that `lp_calloc` takes from Lean's heap does not begin like an object. Read in the code, not seen; without the check it does no harm.
- Installation: `venv` 4.1 s against 3.0, `pip install --no-binary` 20 against 6. No single cause: imports, collections during imports, calls.
- A thread started and joined: 5 ms against 0.09, an old measure.
- Slow tests of CPython's suite, beside ours: `test_math` test_sumprod_stress 8 times (271 s against 32), `test_json` test_endless_recursion 15 times (the time grows with the square of the depth), `test_source_encoding` test_invalid_utf8 6, `test_lib2to3` test_all_fixers 5, `test_unparse` test_files 4.
- gevent's `sendall` copies all of a `bytes` each time (its `_get_memory` is C, which gets a mirror): 58 ms for 100 MB. With 500 MB this alone fails `test__socket` test_sendall_timeout, 0.46 to 0.53 s for 0.21 at most, on `a169d97` as on `37a6a56`.
- `json.loads` of a small text: functions in Python and two matches of white space are most of it (second lot, above).
- `strftime`: 66,600 against 17,100 (3.9 times).
- To confirm on the frozen version: 5 million small lists (18 % fewer instructions announced by `774ee10`).

## 14. The profile

Studied on 24 December 2026 on `eb7f222`, in the build since 25 December. The machine: 4 processors at 2.1 GHz, clang 23.1.3 of Lean 4.37.1.

clang can read a profile, how often each part of the program ran, and use it to place, inline and unroll. No source changes, and what is compiled is the C that Lake already makes.

| Program | time | instructions | misses of the instruction cache | conformance |
| --- | --- | --- | --- | --- |
| as today | 1 | 1 | 1 | 103/103 |
| **with the profile proposed here** | **0.854** | 0.954 | 0.53 | 103/103 |
| profile of CPython's own tests alone, no other option | 0.87 to 0.89 | 0.963 | 0.54 | 103/103 |
| the same and LTO (ThinLTO) | 0.86 to 0.87 | 0.936 | 0.62 | 103/103, see below |
| LTO alone | not known: 0.97, then two passes spoilt by the machine | not counted | not counted | 103/103, see below |
| order of the functions alone | 0.99, within the error | 1 | 1.08 | 103/103 |

Geometric means over the 64 programs. Time: processor time. The line in bold: `pairs.py`, 4 rounds, twice (0.856, 0.854; the program against itself: 0.997, 0.995). The others: whole passes in turn, less exact. Cache: simulated by callgrind (32 KB, 8 ways), since this machine has no hardware counters (`perf stat` gives none here); its count of wrong branches rises (1.12), but its model of a processor's prediction is crude and the time does not follow it. LTO and "order" were counted before LTO was repaired.

- **Each program**: from 0.72 to 1.03; only `sort` is above 1.02, and that is real: 1.05, 1.03, then 1.05 alone in 8 rounds beside a control at 1.00; its instructions are the same (1.00), the cause was not found. For other programs one pass does not tell 2 %: the control itself has two to eight above 1.02.
- Start: no clear difference. Size: 66.7 MB for 64.4. Compiling the C: 156 s for 142.
- CPython's whole suite with the profile (`tests/final/results/eb7f222/suite-profile.txt`): 668 of 669 parts as without it, and the last is better: `test_math` test_sumprod_stress, too slow for its limit before, now passes. No new failure, no crash. 2,214 s added up, for 2,540 and 2,272 in two passes without the profile: the machine moves that much. `tests/embed.sh` passes with a `libpython3.12.so` made of the same objects; its speed was not measured.

### What was needed

1. **Data that is not only small.** CPython's tests for this use (`test.libregrtest.pgo`) give `mapText` only short texts: clang peeled 7 turns off its loop and unrolled it no more, and `upper` lost half its speed (`replace` 1.55). `tests/speed/profile/large.py` adds large texts, bytes, sorts and collections. None of the 64 programs is in it.
2. **`-mllvm -pgso=false`**: with a profile, what ran little is compiled for size; `bytes` lost 24 %, `sort` 14 %.
3. **Two functions left out of the profile**, thus compiled as today: `sortQuick` and `Gc.loosen_walk`. The walk still takes 1.16 times its instructions (not explained), without a loss of time in `gc.collect`.
4. **`-mllvm -static-func-full-module-prefix=false`** and a profile without paths: 8,818 of 29,373 functions were named with the folder of the clone. Without paths, `Eval.c` compiled from another folder gives the same machine code.

### In `lake build`

Since 25 December 2026 the profile is in the repository, `tools/profile/linux-x86_64.profdata` (14 MB, 1.75 as git keeps it: each new one adds that to the history), and `lakefile.lean` gives it to clang.

- No new tool for an ordinary build: Lean's clang reads the profile. Only who makes one needs more, and `make.py` fetches it (conda-forge, clang's exact version).
- Read only on Linux x86-64, where it is made. Without the file, or with one that does not begin as a profile does (clang stops, or crashes on one that is cut short), the program is compiled as before. `LEANPYTHON_PROFILE= lake build` leaves it out.
- `lakefile.lean` looks at the file each time Lake runs, and a hash of it is among the options: another profile, or none, compiles all the C again. Its path is not among them, so two clones can share their results (`LAKE_ARTIFACT_CACHE`).
- With `LAKE_ARTIFACT_CACHE`, clang was given `artifacts/HASH.c`, and a `static` function is `Gc.c;name` in the profile: 9,383 of 10,743 had no counts, without a word (26 December). `restoreAllArtifacts` in
  `lakefile.lean` puts the files under their names first, by hard links: 96 of 10,743 now, and the program is the same, byte for byte, with the cache, without it, and in a second clone that takes all from it.
  What it had cost: 1.0002 on the mean of the 64 programs in instructions, 1.005 at most (`str+=`); the time was not measured. All figures of this page were taken without that cache. `make.py --check` fails where a file has lost its names.
- After a change of the profile alone, 4.5 minutes on 4 processors.
- Measured on the sources of `eb1547b` against the same without the profile, 64 programs, `pairs.py`, 3 rounds: 0.881 of the time (control: 1.000), from 0.74 to 1.04; above 1.02: `sort` 1.04, `split.join` 1.02. The study had 0.854, on another machine.
- A change of Lean's version is the moment to make it again: `lean-toolchain` fixes the clang that reads it.

### When the code has changed

A function whose shape changed, or whose name did, is compiled without counts; the others keep theirs. Nothing breaks.

| Profile and code | time |
| --- | --- |
| made from the same code | 0.854 |
| made on `85c881c`, code of `eb7f222` (5 files changed) | 0.868 (`datetime` 1.43 in it was the machine: 0.83 alone in 8 rounds) |
| a day and a half apart: 113 files, 9,124 lines added, 2,859 removed (`04b827e`) | 0.929 of that code's own time |

So the gain halves after some ten thousand lines: make it again before each version. The last line was measured the other way round, today's profile on the older code; 23,545 of its 29,371 names are there.

### To make it again

```sh
lake build                                                      # a clone that is built
CPYTHON=<checkout of CPython 3.12.16> python3 tests/speed/profile/make.py      # 5 to 8 minutes, on a machine that does nothing else; writes tools/profile/linux-x86_64.profdata
cp .lake/build/bin/leanPython /tmp/old; lake build              # the program with the new profile
python3 tests/speed/profile/pairs.py 4 /tmp/old .lake/build/bin/leanPython     # the 64 programs, with a control
```

`make.py --with FILE BIN` compiles a program with a profile without Lake.

It needs `cc`, `curl`, `unzip`, `zstd`, and conda.anaconda.org. Two profiles of the same code are not the same file: tests end by the clock. A failure of a few tests while it runs is expected (they are stopped after 20 s).

### Made again on 30 December 2026

After four changes that had cost functions their counts (`isSame`, `lenOpt`, the built-in names of a new function, the iterators). Instructions for one turn of a loop, the program with the former profile, then with the new one and the last two of these changes:

| | before | after | |
|---|---:|---:|---:|
| a call of a function with `len(x)` in it | 1673 | 1573 | 0.94 |
| `def f(x): return x` | 1125 | 1058 | 0.94 |
| `class C: pass` | 30275 | 22393 | 0.74 |
| `1.5 * 2` | 1359 | 1295 | 0.95 |
| `len(d)` | 787 | 763 | 0.97 |
| `s.strip()` | 2047 | 2018 | 0.99 |
| `if s:`, `if l:` | 376, 509 | 376, 509 | 1.00 |

What each change costs, with a profile made for each side:

- **`isSame` compares the constants itself** (`VM/Value.lean`): `x is None` for a list 1.03, `True is None` 1.06, the others 1.00 or less. In exchange, `None is None` and `True is True` are theorems that believe nothing of the C.
- **`partial_fixpoint` for the iterators** (`VM/Ops.lean`): loops over a dict, `zip`, `map`, `filter`, `enumerate`, a text, a class with `__next__`: 0.99 to 1.01.
- **The built-in names of a new function** (`builtinsIn`, `VM/Eval.lean`): 100 instructions for each function made, nothing for a call.
- **`stripFn`** (`VM/Strings.lean`): `s.strip()` 1.03.

`make.py --check` leaves aside the files of theorems, which the program does not have.

**The profile is made again at the last commit that changes the program**, after every merge, and nothing that changes it comes after. `make.py --check` sees when this was not done: it fails where a function changed since the profile, and says how many (1 January 2027: 46 functions after a merge of work on the imports, which a measure had found 2 % slower than it should be).
What it does not say is the price: a function that did not change may be reached another way.

### LTO: not worth it

About 1 % more, for a link of 110 s in place of 2. As such it does not link (`lp_early` in `Main.lean` is named only in assembly), and with `Main` alone left out, 517 functions of the C API vanish without a word: 12 conformance programs fail. The 25 files that hold assembly must be left out. Lean's own libraries come as machine code, so LTO cannot reach them, nor can the profile.

Not tried: BOLT; the speed of `libpython3.12.so`; Odoo's server or leanSpec with the profile.

## How to measure

**`set` is not steady in a series.** One and the same binary has given 18.1 (alone), 18.7, 18.9 and 22.2 million instructions for it, so that two versions with the same code differed by 1.17 in some series, and by 1.00 with the two binaries given in the other order, or with `set` alone (`compare.py A B set`). A profile made anew does not
change that. The cause was not looked for further; a likely one, not verified, is where the allocator finds room for the table that grows, after the programs before. Before a change is blamed for it: run it alone.
All from the root of a clone, after `lake build`. `BIN=.lake/build/bin/leanPython`; `CPYTHON` names a CPython 3.12 built with PGO (`python3.12` if it is not set). `tests/speed/README.md` says what each needs.

Before and after a change: keep the former binary, then

```bash
python3 tests/speed/compare.py old/leanPython .lake/build/bin/leanPython
```

which gives the 64 programs in instructions (a quarter of an hour, any load); one statement:

```bash
python3 tests/speed/compare.py old/leanPython .lake/build/bin/leanPython -c "class A: pass" "A()"
```

Where the objects and the instructions of one statement go:

```bash
python3 tests/speed/objects.py -f .lake/build/bin/leanPython 'def f(a): return a||f(i)'
```

Where the time of a whole program goes, by kind of work, then by function:

```bash
python3 tests/speed/samples.py run mine .lake/build/bin/leanPython program.py
python3 tests/speed/samples.py kinds mine
```

What fills the memory of a program: `tests/speed/census` (its first lines say how); bytes of one object: `tests/speed/sizes.py`.

Odoo, once `tests/odoo/README.md` has been followed as far as `apps.sh` (environments `cpy` and `lp`):

```bash
SAMPLES=1 tests/odoo/drive.sh lp lp
python3 tests/speed/samples.py kinds lp 1 2 3 4
```

```bash
STACKS=20 tests/odoo/drive.sh lp-py lp
STACKS=20 tests/odoo/drive.sh cpy-py cpy
python3 tests/odoo/stacks.py lp-py cpy-py 1 parts
```

`CENSUS=1` takes the census at the end. Run one server at a time, and both interpreters in the same hour. An upgrade of the system's C library changes counts of instructions: do both halves of a comparison again.

Before a change lands: the 64 programs, `./test_conformance.sh`, the same with `LEANPYTHON_GCCHECK=1`, `lake test`, the files of CPython's suite that touch the change (`./test_cpython.sh`), all with `LEAN_ABORT_ON_PANIC=1`: a place outside an array is otherwise only told on stderr, and the program goes on.
