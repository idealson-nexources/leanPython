# The evaluator in the logic

What Lean knows of the functions that run a Python program, and what it does not. Code: `VM/Recur.lean` (order, equations of `M`), `VM/Value.lean` (`Res`, `M`),
`VM/Eval.lean` (the evaluator). Tests: `LeanPythonTest/Recursion.lean`, `LeanPythonTest/Kernel.lean`.

A `partial def` is a name without a meaning in the logic: nothing can be proved of it. The 77 functions of the evaluator, which call each other, are now ordinary definitions
that end with `partial_fixpoint`. The code that runs is the one that was compiled before; there is no second interpreter for proofs.

## What a computation is

`M α := BaseIO (Res α)` and `Res α := Option (Option α)`.

| | In Lean | When it runs |
|---|---|---|
| a value `a` | `some (some a)` | the value itself |
| an exception of Python | `some none`, the exception is in `pendErr` | a null pointer |
| never ends | `none` | is never returned: the program is still running |

`M.view x w : End α` says what `x` does from the world `w`: `never`, `err w'` or `ok a w'`. Theorems about programs are said with it.

| Equation | |
|---|---|
| `view_pure` | `ok a w` |
| `view_bind` | what follows runs only after a value, from the world that was left; `err` and `never` go through |
| `view_throw` | `err`, in the world where `pendErr` holds the exception |
| `view_tryCatch`, `view_cases` | the handler runs after `err`, from the world that the body has left (its writes stay), and not after `never` |
| `view_lift` | an action of `BaseIO` always gives a value |

## The order, and why there are two failures

From one world, `never` is below every outcome, and nothing else is comparable. `partial_fixpoint` takes the least fixpoint for this order. It asks that the body be monotone
in the recursive calls: `bind` (`MonoBind M`), `tryCatch`, `cases`, `finally`, `result`, `discard`, `withNum` and `for` over a range are proved so.

With one `none` for both failures, `try` would answer what never ends by running its handler: `never ⊑ x` would not give `try never ⊑ try x`. So `tryCatch` would not be monotone, and
the logic would say of `try: loop() except: …` that it ends. `no_handler` states the contrary for a loop that writes at each turn.

**`never` does not say what the machine does.** `Out.bot` has a world only because the type asks for one: it is arbitrary, and `view` does not show it. The writes that an endless loop has
made are not described. A run that is cut by an exception keeps them (`turns`), and that is an ordinary end.

## What may be deduced, and what may not

`M.admissible_view`: a property of all runs of `x` passes to the fixpoint **if it holds of `never`**. So

* "if it returns, it returns `a` and leaves these objects" can be proved by induction on the fixpoint;
* "it returns" cannot. It is proved by following the equations of a program, step by step, up to its end.

A theorem that only says the first must say so in its statement. A statement `view x w = .ok a w'` says both.

## What still has no meaning in the logic

* `partial def` that remain and that the evaluator calls: `closeGen`, `stepSub`, `excMatches`, `splitExc`, `importModule`… Their results are unknown constants. A proof that meets
  one of them stops there; it does not become wrong.
* functions reached through a cell (`callHook`, `attendHook`, built-in functions kept in values): what the cell holds is a hypothesis on the world.
* the primitives of `Cell`, in C: `docs/identity.md`. Lean knows no equation for them; what a proof needs of them is a hypothesis in its statement, never an `axiom`.
* that the compiled code does what the definitions say: the compiler of Lean, the C compiler and the `@[extern]` functions are trusted (`LeanPythonTest/Logic.lean` lists those that
  replace a definition).

## Rules for a function with `partial_fixpoint`

* No recursive call inside `toBaseIO`, `casesIO` or another action of `BaseIO`: use `cases` or `try`.
* A computation handed to a helper needs a lemma `@[partial_fixpoint_monotone]` for this helper, in `Recur.lean`.
* No recursive call kept in a closure that is put in a cell.
* The proof of monotonicity splits every `match`. It gets slow when tests that do not recur stand between two recursive calls: put them in a function of their own (`dictAnd`, `answered`,
  `genLeave` were made for that). One case took more than 100 s before and one second after.
