# A loop over the characters of a text: what the kernel can follow

1 January 2027, from `46e71e11`. What is between the two rules of `enumerate` below has a name since; nothing else here changes the program that runs. The example, written for this page:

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
| `enumerate(c)` | a name, a call of a class: `callAny`, `instantiate`, `lookupMro "__new__"`, `checkedNew`, `enumNew`; three new cells: the iterator of the text, the last tuple, the iterator | definition over reads of the class, as for `range`; `enumNew`, `enumCall` (`Containers.lean`) and `newFn` (`Mod.lean`) were local functions of an `initialize`, which no theorem can name: they have names now |
| each turn | `forLoop` → `nextV` → **`iterStep`: opaque, and asked first at every turn**. It steps the text and makes the tuple in C. Only where it gives `unbound` does `nextLast` → `iterMore`, in Lean, follow: at the end, and for a character that is not ASCII | `iterStepPrim` opaque, type `BaseIO Value`; `iterMore` definition |
| the tuple that is used again | in C, or `lend` in Lean | see below |
| `i, d = …` | `assign` of a `T.seq`: `unpack`, `assignAll` | definition; `KernelMixed.lean` has a pair from a constant |
| `i % 2 == 0`, `+=`, the last line | as in `KernelInt`, `KernelDivide` | theorems there |
| `int(d)` | `callAny`, `instantiate.ofOne`, **`convQuick`**: for a text of at most 18 bytes, `plainNat?`. So `int.__new__`, `toInt`, `intParse` and `natOfDigits` **do not run** | definition, down to **`digitsPrim`, `chunkPrim`: opaque; `decNat`: `partial`** |

`convQuick` asks first if the class is `str`, and a class is compared by its address: that `int` is not `str` is known to no theorem (`isCls_self` says only that a class is itself).

## What is proved

`VM/KernelTextLoop.lean`; axioms: `propext`, `Classical.choice`, `Quot.sound`. No code that runs has changed.

| Part | Theorem | From what |
|---|---|---|
| `a = b = 0`, `i, d = (x, y)` | `does_assign_both`, `does_assign_pair` | definitions, and the laws of a variable that `Does` takes everywhere |
| the loop, for any target and any iterator | `each_rule_any` (`iter_rule_any` was for one name) | definitions |
| the iterator of an ASCII text, and `enumerate`, in Lean | `more_text`, `more_counted` | reads and writes of the two cells (`Counted`) |
| the tuple that is used again, in Lean | `lend_size`, `pair_size`: the same pair, whoever holds the last one | definitions; nothing is asked of `alonePrim` |
| one turn, and the end, by either way | `does_next_counted`, `does_next_counted_over` | `Counted`, with its law `quick` on `iterStep` |
| `for g in enumerate(s)`: all the characters, in order, or the outcome of the body | `counted_rule`, `does_for_iter` | the same |
| `int(d)` from the name to the number | `does_int`, `int_any`, `int_quick` | `Digits`, `IntClass` |
| `s[-2::-1]`, 2 to 262144 ASCII characters | `view_back`, `slice_back`, `does_sub_slice` | `Backward`, and types that are there (`strCut`) |
| the same, of any length that fits in memory: that text, or `MemoryError` | `back_or_memory` | `Backward`, `Ref.Fits s`, and that `tryRoom` leaves what is told (`Roomy.asks`, `KernelText.lean`) |

`VM/KernelTextRoom.lean`, on what the slice does when memory is refused:

| Part | Theorem | From what |
|---|---|---|
| **the exact outcome of `s[-2::-1]`, for every length that fits**: two questions may be asked, for `n - 1` bytes and then for `4 * (n - 1)`, each from 2 MB on, **the second in the world that the first one left** | `slice_exact`, with `granted`, `asked`, `price` | `Backward`, `Ref.Fits s` |
| no question up to 524289 characters: the text, in the same world | `slice_normal`, `allowed_few` | `Backward` |
| more than 64 GB is refused in every world; so from 17179869186 characters on, `MemoryError` always | `above_cap`, `slice_refused`, `allowed_huge` | definitions; not `Backward` |
| what is raised is a new instance of the class that the interpreter has under the name `MemoryError`, without arguments, and what was told stays told | `told_memory`, `told_sliced` | the laws of `Ground` for a new exception, `excT "MemoryError" = .cls me` (`excT_class`: there is such a `me`), `Roomy.asks` |

Under a limit of 1.5 GB (`ulimit -v`), 300 million digits give `type(e) is MemoryError`, no arguments, from the line of the slice, and the next call answers.

`%`, `*`, `+`, `-`, `==` and `+=` on integers have their theorems in `KernelInt.lean` and `KernelDivide.lean`. The whole function is put together below.

### The whole call

`VM/KernelTextEnum.lean` and `VM/KernelTextCall.lean`, for the same function with the sum in a variable, as programs often write it (`checkCode`, the tree that the compiler makes, whatever the positions):

```python
    total = b * 3 + a
    return (10 - total % 10) % 10
```

| Part | Theorem | From what |
|---|---|---|
| `enumerate(s)`, from the name to the iterator, three cells more | `told_enumerate`, `plain_instantiate`, `enum_made` | the laws of `Ground`, `PlainSeen` (what is read of the class), and **`NewTurns`, the law of the new cells** |
| a call whose outcome depends on the world where its body begins | `told_goes_at`; `begun`: that world, computed from the one of the call | the laws of `Ground` |
| **the outcome of the call, for every text of two digits or more that fits**: where both answers are yes, the number `checkOf`; where one is no, a new instance of `MemoryError` comes to the caller | `checksum_call` | all that is below |
| from 2 to 524289 digits: the number, with nothing supposed of what the memory would answer | `checksum_few` | the same; it follows from `checksum_call` |
| from 17179869186 digits on: `MemoryError`, whatever the memory would answer | `checksum_huge` | the same |
| what the number is: between 0 and 9, and with it three times the sum of the even places, from the right, plus that of the odd ones is a multiple of ten; no other number is | `check_spec`, `check_only` | arithmetic |

**Each answer is taken in the world where the question is put.** `sliceAsks f #[s] w` is that world for the first question, computed from the world `w` of the call: the frame is open, the first statement has run, the operand is read. The second question is put in the one that the first leaves. The statement asks nothing of these answers, neither that they agree, nor that
they are those of `w`. The theorem gives the worlds; it does not say that some exist.

**What is supposed**, all of it: `Ground`, for the frame, the names and the exception; `NewTurns`; `PlainSeen` and `IntSeen`, for two classes; `Digits`, `Backward`; that the question to the system changes nothing of what is told (`Roomy.asks`); which class `excT "MemoryError"` is, and that the end of its instances runs no code (`X.mild`); `Ref.Fits s`; that the depth is under the limit, and
that **three objects can be made before the collector is due**.

**What these leave out.** `Ground` and `Counted` say that nothing waits (`Still`) wherever something is told: no tracing, no signal, no other thread that asks for its turn, no collection that is due, a stack that is not low, and that small objects are always had. In a run where one of these comes, the theorems say nothing. So "no exception but `MemoryError`, and only from the slice" is true under them only:
a signal may raise `KeyboardInterrupt` in the loop.

**Where 262144 comes from**: `getitem` calls `sliceRoom` for a text of more than `0x40000` bytes, which asks for room through `sizeOk`; that one asks the system from 2 MB on, and the answer may be no. So without a bound `MemoryError` is a possible end, in CPython as here, and `back_or_memory` says so. `Ref.Fits s` is
`s.utf8ByteSize + 1 < USize.size`: for Lean a text may be longer, one that is in memory is not. The iterator has no bound of its own in the theorems; above 2^63 the C gives nothing and the way in Lean follows, which `quick` allows.

## What is asked for: four candidates, adopted by nobody

1. **`Counted`**, whose fields speak of the turns that exist only (`k` less than the length; the end, at the length). Its law **`quick`**, on what C does (`iterStepPrim`, opaque): at the turn `k` it gives nothing and changes nothing that is told; or it gives `(k, s[k])`, and both places go on by one. It is the law `Walk.quick` of a dict, for another kind of iterator. It asks nothing when the text is at its end but that C gives
   nothing. The other fields are reads and writes of cells, a stack that is not low, and that `lend` and a write of `last` leave the rest alone.
2. **`Digits`**: `plainNat?` of one ASCII digit is its number.
3. **`Backward`**: for an ASCII text that fits in memory, `latin1 (pickBytes s.toUTF8 k (-1) (k + 1))` is its first `k + 1` characters in the other order.
4. **`IntClass`**: `int` is a class, its address is none of those of `str`, `type`, `bool`; its record has no metaclass and is not native. Of the kind of `Ranges`, for `range`.

5. **`NewTurns`**, in the place of `Begins`: the three cells that `enumerate(s)` makes, where three objects can be made, are cells of their own. What was told is told; the iterator stands at the first character (`Counted`); and a body that runs leaves its two places as they are (`Turns.beside`: the laws of `Ground`, with what the cells hold beside). It says what `Ground` says of a new list.
   It does not say that two iterators live side by side.
6. **`PlainSeen`**, **`IntSeen`**: what is read of the classes `enumerate` and `int`, the same wherever something is told. Of the kind of `Any.Ranged`, for `range`.

`Begins` (`KernelTextLoop.lean`) was the whole of the call, supposed; no theorem needs it any more.

What the law 1 does not say: the tuple that C writes again is the same object as the one given before, if nobody has it. For Lean a tuple is a value, which nobody can change; that C writes over it only when nobody else holds it (`lean_is_exclusive`) is believed, as it is for the other fast ways. Nothing is said of the identity
of these tuples (`is`, `id`).

**They hold together** (`VM/KernelTextLoopModel.lean`). `Model.counted_world`: on one machine and in the same worlds, the laws of `Ground`, `Counted`, the reads of `IntClass`, and a world to begin with, for any text. `meant_digits`, `meant_backward`: `Digits` and `Backward` are true of plain definitions of what the C should do. One thing is outside: what
constants are (`intT`, and the three addresses), as for `range`. This shows that no contradiction follows from them, not that the C obeys them.

`Model.call_world` (`VM/KernelTextCallModel.lean`) is for the whole call: one machine, the same worlds, `Ground`, `NewTurns`, `PlainSeen`, `IntSeen`, the questions to the memory with their cap, a function whose code is `checkCode`, both names, and a world where the call may begin. **The memory answers as one likes under the cap**, each question by its number: always yes; always no; yes, then no; no, then yes. The theorem gives the two answers one by one, in their order and in the same world: `granted (n - 1)` is the first, `granted (4 (n - 1))` in the world that the first leaves is the second, so that a yes followed by a no is told from the opposite. After a no the interpreter does not put the second question; what the model would answer there is said all the same. From 524290 to 2097153 characters only one question is put, and its answer is the first.
For this the laws of `Ground` are shown to stay those of a machine that has something beside (`ground_beside`), where the iterator and the count of the questions are. `new_turns_iff`, `int_seen_iff`, `questions_iff`: what the theorems ask of the interpreter is what is said of any machine. That machine has one iterator at a time.

**Trials** (`LeanPythonTest/TextLoop.lean`): 1207 texts of digits, the function beside a computation with lists; 300 characters, by C and by Lean, tuples kept or not, both cells read before and after each step, the kept tuples read again at the end; the 128 ASCII characters; the functions in C beside what they mean. Of a text that is not ASCII
the place is counted in bytes, and `Counted` is false of it. Three altered laws are refused, each by a proof: a digit read as one more, the characters in the order of the text, turns numbered from 1.

**Trials of the whole call** (`LeanPythonTest/TextCall.lean`): the tree that the compiler makes is `checkCode`, **by `readCheck`** (`VM/KernelTextTree.lean`), whose type says that what it reads of a block makes this very block again (`{ q // b = q.code }`): what is tried is that it answers, and the rest is proved; a block where the second branch reads the slot 5 by another name, which an earlier pattern took for `checkCode`, is refused; 600 texts of 2 to 61 digits, and texts of 524289, 524290, 2097153 and 2097154, beside `checkOf`; what `PlainSeen` asks of the class `enumerate`, read in the interpreter. Refused by proofs: the weights the other way round; both questions put in the first world; the call as one that always gives a
number; an iterator that begins one turn ahead.

**Where the memory is short** (`tests/checksum_memory.py`, Linux): the same function, with 2, 18, 524289, 524290, 2097153 and 2097154 digits, where the addresses are limited and blocks of 2.2 MB were taken until one was refused. With all of them held, leanPython gives the number up to 524289 and `MemoryError` from 524290 on; with one let go of, 524290 has its number again, and
for 2097154 the first question is granted and the second refused: `MemoryError`; without a limit, six numbers. After each refusal the next call answers. The first two are two kinds of memory of `Model.call_world`. CPython asks nothing beforehand and needs less: there it gives all the numbers.

## What would make fewer of them

None of this is done here; each changes a source of the interpreter.

* **`noStr`, `noType`, `noBool` cannot be had from what is there**: `isCls` compares two `U.addr`, which is opaque, and the classes are constants of an `initialize`. `Facts` tells of the classes of a program and says nothing of their addresses; `RangeRecords.others` asks the same for `range`.
* **`Digits` can become a theorem.** `digitsPrim` and `chunkPrim` get types that say their result, as `hasBytePrim` has (for `chunkPrim`, under the condition that the text is digits and the end is inside), and `decNat` and its `row` get `termination_by` in the place of `partial`. Tried apart, on a copy of these lines: `plainNat?` of a digit is then proved
  with the three axioms, and every function of C that Lean makes of them is the same, but for the names of variables. What is believed moves into the two types; it does not go away.
* **`Backward` likewise**, with types for `pickPrim` and `latin1Prim`: `Meant.pick` and `Meant.text` are what they would say. Not tried.
* **`quick` stays**, as for a dict: `iterStep` is C that writes cells. Without the fast way for texts in `enumerate`, `more_counted` would be enough, and the loop slower: not proposed.
