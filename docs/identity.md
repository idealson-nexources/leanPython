# Identity of numbers, texts, ranges and slices: a study

Asked on 26 December 2026, after the order of [priorities.md](priorities.md). Nothing of it is in the interpreter: `is` and `id()` still go by the value for these types ([next-language.md](next-language.md), 1.10). The decision is the owner's.

**In short.** An immutable object of Python is already one object of Lean, and that object already has an address, which tuples and `bytes` have used for a while. A prototype of 40 lines does the same for the other types. It costs nothing that can be measured (instructions: 0.999 of before over the 64 programs; memory: the same), all rules of identity but those of a list of 54 functions come out as in CPython, and what those need is known. It does not give a proof of anything: for that, `is` must leave the pure functions, which is a small change, or each object must carry its identity, which is a very large one.

The programs are in `tests/identity/`: `rules.py` (what keeps an object and what makes a new one, for 9 types), `constants.py` (constants, names, interned texts), `same.py` (each method and operator of these types, and functions of some modules: is the result one of the arguments?). Run them on both interpreters and compare. `prototype.patch` is the prototype, on `4a13fb6`.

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

## 5. What to do, if it is decided

1. A' and not A: `is` in `BaseIO`, also for tuples and `bytes`, where the false theorem is today. It is the only one of the four ways that serves aims 2 and 3 without a cost.
2. A table of interned texts that forgets none: `shareNm` has 65,536 places, and a name that takes the place of another ends its identity.
3. The 54 functions, one by one, with `same.py` as the judge.
4. `rules.py`, `constants.py` and `same.py` into `tests/conformance`: they are what tells if a version of Lean begins to take objects apart.
5. `getrefcount`.

A guess: two to three days. The risk is a program that works today because `is` is generous, where CPython's answer depends on the interning of a text: the suites of packages have to be run again.
