# The alert of the count of objects: a study

Today a theorem on a run that makes `n` objects asks for `n ≤ s.left`: that no alert comes meanwhile (`docs/kernel.md`, "The budget"). This page says what the interpreter does at the alert, what could be stated instead, and what would stay
assumed. **Nothing of it is a law of the interpreter's bundles yet.** What was tried, and the statement with its smallest proof, are in `LeanPythonTest/Alert.lean`.

## What happens

1. `Gc.tick 0`, in C, takes one off a counter of the process. When what remains is a multiple of 1024 it writes `Gc.due` and `attention`, and goes on: no code runs there.
2. The alert so comes **in the middle of a statement**. Until something deals with it, each `if ← attending` of the evaluator takes its other branch: 79 places in `Eval.lean`. Most of them do nothing more when nobody traces and `tracemalloc` is
   off (`memSee`, `traceIn`); some go another way to the same result (`callT` for `callV`, `iteTraced`, the unpacking of a tuple through a tuple).
3. At the next statement (`attendJ`), at the end of a `return` (`attendOf`), at the end of a body (`bodyLast`), or in the call of a method or function, one of two things runs, or both:
   * `runPending`. If `gc` is on, and the whole count is used up (200,000 objects at least, unless a program chose another pace) or the process has grown much (`bulky`), it collects. Then it frees what waits, runs the finalizers and callbacks
     of what has died, and writes `attention` again: false, unless something else asks for it.
   * `attendHook`: memory that was refused, signals, the turn of another thread, faulthandler, the calls that C asked for. None of these is caused by the count.
4. A collection empties the cells of dead cycles only. It runs code of Python in three cases: a dead object has `__del__` or another finalizer; a weak reference to it has a callback; `gc.callbacks` is not empty.
5. The count then goes on. Without a collection the next 1023 objects are silent. **After a collection that number is anything from 0 to 1023**: the new pace, less one, modulo 1024. No number can be promised.

## What was tried

| Question | Result |
|---|---|
| 12 functions, the alert at their 1st, 2nd… 30th object, against the run without alert | 0 wrong of 360 without a collection, 0 of 360 with collections |
| silent objects after the alert | 1023; after a collection 299 and 0, for two paces that a program may choose |
| a dead cycle that says nothing, then an alert | nothing changes, with a collection or without |
| a dead cycle with `__del__`; a weak reference with a callback; `gc.callbacks` | with a collection a list that was told has one or two items more: the law is false of these worlds |

Not tried: a signal or another thread at the same moment, memory refused, embedded interpreters (`hosted`: they never collect there).

## The statement

Two families of worlds, for the same tale: `P s`, where nothing waits, and `Q s`, where the alert waits and nothing else.

```
structure Alerts (P Q : Stock → World → Prop) : Prop where
  tick : ∀ s, Leads (P s) (Gc.tick 0) fun w => P (s.less 1) w ∨ Q (s.less 1) w
  waits : ∀ s w, Q s w → (attending w).val = true
  waits_keeps : ∀ s, Keeps (Q s) attending
  untraced : ∀ s w, Q s w → (tracing.get w).val = false
  untraced_keeps : ∀ s, Keeps (Q s) tracing.get
  looks : ∀ s v, Does (Q s) (attendOf v) () (Q s)
  settles : ∀ s w, Q s w → ∃ n, P { s with left := n } (after runPending w)
```

`tick` has no condition any more. `settles` gives back a quiet world where the same is told, and says of `left` only that there is one, 0 included; so a proof for any number of objects must go through an alert at each of them, and cannot count.

**Proved from it** (`returns_through`): if the expression of a `return` leads to `P s' ∨ Q s'`, the body gives the same value either way, and leaves a quiet world where `s'` is told. That is enough for a function whose one object is made by
its last `return`. It uses the equations of `bodyFrom`, `bodyValue` and `bodyLast`.

## What would stay assumed

`settles`, and it is the heavy one. It cannot be proved in the kernel: `runPending` and `collect` are `partial`, so their results are unknown constants, and the search of the collector reads raw memory. An equation for `runPending` would serve the
path without a collection only. It says three things:

* the collector is right: it empties no cell that the program can still reach. `LEANPYTHON_GCCHECK=1` compares each collection with a full search: a test, not a proof;
* **all the garbage of the process is silent**, not only that of the program that is followed: no finalizer, no callback of a weak reference, `gc.callbacks` empty. This belongs to the meaning of `P`, at the start and in every world that the laws lead
  to. The values of `Quiet` die in silence; what modules that were imported left behind is a condition on the start (true after `gc.collect()` with no callbacks);
* what is told of a cell that nobody can reach is not observed, as for `ends` today.

`looks` is about cells that already count as quiet today: it says of the worlds with an alert what `quiet` says of the others, that no signal, thread or lack of memory comes at that moment.

It is not weaker than `0 < s.left` in the sense of logic; it is of another kind. `0 < s.left` is a condition on each start, which fails for one start in 1024 when one object is made. The new one is a law that is asked once, holds of all starts
with silent garbage, and adds the collector to what is trusted. Both may stand: the theorems of today keep their condition and need no collector.

## What it costs

| Step | What it takes |
|---|---|
| 1. The end of a body (the client of today) | done above for `bodyValue`: about 30 lines. To do: the rule of a call that takes it, `tick`, `looks` and `settles` for the told worlds (`Any.Ground`), and `News.list_` said of `Q` too, since the cell is made after the alert |
| 2. A witness | the machine of `Model`, which counts already, with a mark for the alert, an operation that takes it off, and a count that begins again anywhere: one machine for all laws together, or the bundle is not to be used |
| 3. A trial | the random runs of the laws, with a real alert at any object, with a collection and without, and the three altered worlds above as refusals |
| 4. An object in the middle of a statement, or in a loop | every rule crossed between the object and the next statement needs its second branch. The theorems name `attending` on about 190 lines; each `Makes` would lead to `P ∨ Q`. This is a second version of most of the evaluator's rules |

If it is ever done: steps 1 to 3 only, in bundles of their own, so that no theorem of today changes. Step 4 only if a program asks for it. No change of the interpreter is needed.

**Working decision, 30 December 2026: not done; the theorems keep `0 < s.left`, written in their statements.** To trust the whole collector, and the silence of all the garbage of the process, for one condition on the start is heavier than what it
would take away.
