# Identity of numbers, texts, ranges and slices

**Decided by the owner on 26 December 2026: `is` compares the address of the object of Lean, variant A' below.** So done, in stages:

- `Value.is` and `Value.isSame` (`VM/Value.lean`) are actions in `BaseIO`, for tuples and `bytes` too. One fact is stated of them, in their type: yes means the same value, or the same cell (`OneObject`). `LeanPythonTest/Logic.lean` says what is known and what is not. Nothing says that an object which is passed on stays the same: only programs do, `tests/conformance/identity_rules.py`, `identity_constants.py`, `identity_same.py`, recorded from CPython 3.12.16. A new version of Lean's compiler can change this, and they would tell.
- `id()` is that address; `pickle`, `copy.deepcopy`, `marshal` go by it.
- One object each, whatever its address: the integers from -5 to 256, `""`, `b""`, `()`, a text of one character up to U+00FF, one byte (`oneInt`, `oneText`).
- The table of interned texts (`shareNm`) grows, and lets go only of what nothing else refers to. Names, constants that look like names, `sys.intern`, `setattr`, the names of attributes in a pickle go through it; `Nm.plain` makes a key that is not interned (`**kwargs`, `json`).
- Equal constants of a module are one object, also when read from the cache (`shared`, `VM/Compile.lean`; `VM/Tree.lean`).
- C code gets one block for a number as long as it holds it, so that `==` between pointers and `is` agree (`toC`, `keyOf`, `VM/Capi/Core.lean`).

**To write code that keeps identity**: give back the `Value` that was received, not `.str s` or `.float f` made again from what it holds; `freshInt`, `freshFloat`, `newText` where CPython makes a new object of an equal value.

**What it cost** (instructions, 26 December, against `27c4d9b`, the last commit before): the 64 programs of `tests/speed` 1.003 on average, 0.94 to 1.03. The memory of an object does not change (`tests/speed/sizes.py`), but for an empty class, 1154 bytes to 1259. Numbers that go through C: 900,000 integers out of `numpy` and back (`tolist`, `array`) 1.07, floats 1.03, imports included; most of it is `toC.number`, which looks for the block, enters it and binds it, some 360 instructions each time. The price in `black` alone is not known: measured together with the shorter end of blocks, it takes 7.3 % less.

What follows is the study that the decision was taken on; its programs are now the three above, its prototype is in the history (`608e614`).

## 1. What CPython does

| | Rule |
|---|---|
| To compute | Makes a new object, also when an equal one is there: `float("1.5") is float("1.5")` is false |
| To keep, pass, return, iterate, unpack, copy (`copy.copy`) | Gives the object itself. So for a key: a dict keeps the first of two equal keys |
| Small integers, -5 to 256 | One object each, however they are made |
| `""`, `b""`, `()`, a text of one character up to U+00FF, one byte | One object each |
| Constants of a module | Two equal ones of the same type are one object in all functions of the module compiled together; two modules have each their own |
| Constants made only of `A-Z a-z 0-9 _`, and all names (variables, attributes, functions, keywords written in a call) | Interned: one object in the interpreter, as with `sys.intern` |
| `setattr(o, name, v)`, and a pickle for the names of attributes | Intern the name. `o.__dict__[name] = v` and `f(**{name: v})` do not |
| `json.loads` | One object for equal keys of one call |
| A function that has nothing to do | Gives its argument for most types (`s[:]`, `s.replace("q", "")`, `+x`, `int(x)`, `"%s" % s`), a new object for some (`s.lower()`, `x + 0`, `-(-x)`). No general rule: the C code of each decides |
| `pickle` | Two references to one object stay one object |
| `weakref.ref` | Refused for all these types |

## 2. Three ways

**A. The address of the object of Lean.** `Value.float f` is a block of memory as soon as it is not taken apart; `Value.str s` refers to the block of its text. `Value.is` compares addresses (`sameObj`, `sameStr`), but for the objects of which there is one each; `id()` is the address.

- For: nothing to allocate, nothing to change in the 4,600 places that name these constructors.
- Against: code that takes `.float f` apart and puts it together again gives a new object. Lean promises nothing here, and a new version of its compiler may do it where this one does not. Only tests tell. None of the ways to keep or pass an object that `rules.py` goes through loses it today.
- Against: **`Value.is` as a pure function says something false.** From `a = b` the kernel proves `a.is b = a.is a`, as for any function; the program answers false to the first and true to the second when `a` and `b` are equal floats in two places. This is so now for tuples and `bytes`.

**A'. The same, but `is` asks memory.** `isSame (a b : Value) : BaseIO { r : Bool // r = true → a = b }`, opaque. Then nothing false can be proved. What can: the same object has the same value. What cannot: that an object that is passed on stays the same. That belongs to a stated semantics (cells, places, `is` on places) that the evaluator is said to refine, with the address as what is trusted. About 160 places call `Value.is` outside `Capi/`, most of them already in `M`; `sameObj` in `Dict` and `PSet` is called from pure code and has to be looked at one by one.

**B. Each object carries its identity.** `.float (f : Float) (id : Nat)`, and the same for texts and large integers, with a counter in the state of the interpreter. `is` compares the numbers: pure, true, and what is proved of it is proved of the program. Every place that makes such a value (part of 1,996 for texts, 2,024 for integers, 326 for floats) must take a number from the state, so must be in `M`: `repr`, constant folding, the arithmetic of `Dec`… are not today. Memory: 8 bytes more for each float and integer (16 now) and for each text. Not tried; the instructions are not known.

**C. Each object in a cell**, as lists are: `.float (r : U)`. The uniform model, the simplest to reason about, and a second allocation for each number. Each reading of a number becomes an action. Not tried.

A and A' differ by types only: what was measured on A holds for A'.

## 3. The prototype (A)

`Value.is` and `idOf` as above; constants of a module shared for all types and not only tuples and `bytes`; constants made of name characters, and `sys.intern`, through the table of names that is there already (`shareNm`, `Value.lean`).

| | now | prototype | CPython |
|---|---|---|---|
| Instructions, 64 programs of `tests/speed`, geometric mean | 1 | 0.999 (0.950 to 1.010) | |
| Bytes for an integer, a float, in a list of 1,000,000 | 23.1, 23.1 | 23.1, 23.1 | 40.3, 40.2 |
| Bytes for `"k%d" % i` | 71.3 | 71.3 | 56.3 |
| Lines of `rules.py` that differ (of 169), but for `getrefcount` | 27 | 4 | |
| Lines of `constants.py` that differ (of 23) | 11 | 5 | |
| Programs of `tests/conformance` that fail (of 231) | 0 | 2 (`monitoring_local`, `tree_constants`) | |
| Files of CPython's suite tried: 54, 15,225 tests | | 13 tests fail that did not; of the tests that `known.txt` gives to the comparison by value, two still fail (`test_getnewargs`, `test_subinterp_intern_dynamically_allocated`); `test_capi` was not run | |

What the 13 want: interned names in pickles of attributes, in constants inside tuples and frozensets, in `marshal`, for the rounding modes of `decimal`; `expandtabs`, `replace` and `* 1` that give their text back. `tree_constants` and `test_merge_constants` are about constants read from the cache or merged. `monitoring_local` is not explained yet.

`same.py`: 395 lines from CPython, 129 of them missing here, from 54 functions: `max`, `min`, `sum`, `round`, `splitlines`, `+` with an empty text, `int(x)`, `float(x)`, `copy.copy`, `math.floor`… Each has to give back its argument (the `Value`) in the place of what it holds. 5 lines too many: `__getnewargs__`, which must make a copy.

## 4. What it makes true

- **`is` and marks.** `NOTHING = float("nan")` or a text made for this purpose is told from an equal one.
- **`id()`** differs for two objects that live together, and may be given again when one is gone, as in CPython. Dicts by `id()` keep equal objects apart; today they lose one.
- **`pickle`, `copy.deepcopy`** go by `id()`: two equal texts that are two objects are written twice, as in CPython; today the second is a reference to the first. The bytes of a pickle become those of CPython in this respect.
- **`sys.getrefcount`** can read the count of the object of Lean (today a constant that means "immortal"). Not done in the prototype. The number is near CPython's, not equal: Lean does not count what it only borrows.
- **`weakref`**: nothing changes, these types refuse it in both.
