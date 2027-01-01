# A loop over the characters of a text: what the kernel can follow

1 January 2027, from `46e71e11`. Nothing here changes the program that runs. The example, written for this page:

```python
def checksum(s):
    a = b = 0
    c = s[-2::-1]
    for i, d in enumerate(c):
        if i % 2 == 0: b += int(d)
        else: a += int(d)
    return (10 - (b * 3 + a) % 10) % 10
```

`s` is a text of ASCII digits, of two characters or more.

## The way that really runs

Read in the sources; the compiled form was printed by the interpreter. *Definition*: the kernel can unfold it. *Opaque*: it is C, and Lean knows its type only. *`partial`*: Lean knows that it exists, and no equation.

| Step | What runs | For the kernel |
|---|---|---|
| `a = b = 0` | `S.assign #[a, b] (const 0)`: two `setLoc` | definition; no theorem yet for two targets |
| `s[-2::-1]` | `getitem` of a `Value.str` with `slice(-2, None, -1)`, `copySpan`, `Text.slice`, `strSlice` | definition, down to `strCut` (its type says its result) and **`latin1 (pickBytes …)`, two opaque functions whose types say nothing** |
| `enumerate(c)` | a name, a call of a class: `callAny`, `instantiate`, `lookupMro "__new__"`, `checkedNew`, `mkEnum`; three new cells: the iterator of the text, the last tuple, the iterator | definition over reads of the class, as for `range`; `mkEnum` is a local function of an `initialize`, so that no theorem can name it |
| each turn | `forLoop` → `nextV` → **`iterStep`: opaque, and asked first at every turn**. It steps the text and makes the tuple in C. Only where it gives `unbound` does `nextLast` → `iterMore`, in Lean, follow: at the end, and for a character that is not ASCII | `iterStepPrim` opaque, type `BaseIO Value`; `iterMore` definition |
| the tuple that is used again | in C, or `lend` in Lean | see below |
| `i, d = …` | `assign` of a `T.seq`: `unpack`, `assignAll` | definition; `KernelMixed.lean` has a pair from a constant |
| `i % 2 == 0`, `+=`, the last line | as in `KernelInt`, `KernelDivide` | theorems there |
| `int(d)` | `callAny`, `instantiate.ofOne`, **`convQuick`**: for a text of at most 18 bytes, `plainNat?`. So `int.__new__`, `toInt`, `intParse` and `natOfDigits` **do not run** | definition, down to **`digitsPrim`, `chunkPrim`: opaque; `decNat`: `partial`** |

`convQuick` asks first if the class is `str`, and a class is compared by its address: that `int` is not `str` is known to no theorem (`isCls_self` says only that a class is itself).
