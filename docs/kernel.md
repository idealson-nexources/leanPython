# The evaluator in the logic

What Lean knows of the functions that run a Python program, and what it does not. Code: `VM/Recur.lean` (order, equations of `M`), `VM/Value.lean` (`Res`, `M`),
`VM/Eval.lean` (the evaluator). Theorems: `VM/Kernel.lean`, `VM/KernelExc.lean`. Tests: `LeanPythonTest/Recursion.lean`, `LeanPythonTest/Kernel.lean`.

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

## Proved on the functions that run

| In `VM/Kernel.lean` | |
|---|---|
| `quick_const`, `quick_loc`, `quick_unbound` | a constant; a local variable, read once; an unbound one goes on in `evalB`, which raises |
| `args_ok` | the values of the arguments stand in the order of the source, each evaluated in the world that the one before has left |
| `args_err` | the first argument that raises ends the call, in the world that it has left; none of those after it runs |
| `append_eq` | `o.append(x)`: the receiver, then the argument, then `listPush` |
| `call_one_eq`, `len_list` | `len(x)`: the function, then the argument, then the size that is read |
| `expr_eq` | an expression as a statement |
| `body_next`, `body_left`, `body_err`, `body_ret`, `body_ret_err`, `body_end` | `bodyFrom`: a statement of a function runs to its end, returns from within, raises; `return e`; no statement left |
| `run_ok`, `run_err`, `run_too_deep`, `error_eq` | `runBody` and `bodyError`: the depth, the frame and the position of the caller come back, after a value or an exception; at the limit the body does not run |
| `call_usual`, `call_plain`, `bind_positional`, `bind_defaults` | `callFunc`: the two quick ways in, and what `bindArgs` gives |
| `call_body`, `call_body_err` | **a call, from what its body does**: the same value or the same exception, the depth of the caller, and what the body made true still is |
| `call_param` | `def f(p0, …, pk): return pi` gives the `i`th argument |
| `quick_loc_raises`, `call_unbound` | a variable without a value raises `UnboundLocalError`, and so does the call |

| In `VM/KernelExc.lean` | |
|---|---|
| `block_next`, `block_err`, `block_ret`, `block_end`, `ret_eq` | `execFrom`: the statements of a `try` or of a clause |
| `raise_exc`, `raise_exc_err`, `raise_again`, `toExc_instance`, `toExc_class` | `raise e`, `raise` |
| `try_next`, `try_ret`, `try_never` | nothing raised: no clause runs; nor when the body never ends |
| `try_caught`, `try_passes`, `try_raises` | the body raised: a clause ends it, none takes it, or a clause raises. The clauses begin from the world that the exception has left |
| `clause_hit`, `clause_miss`, `clause_all`, `clause_named`, `clause_none` | which clause runs |
| `try_once`, `write_then_raise` | **what was written before the exception stays, and the clause runs once** |
| `call_append_caught` | a whole call: `append`, `raise`, `except`, `append`, `return` leaves `l + [x, y]` |

## How the runtime is spoken of

`says x w` is the outcome of a primitive from the world `w`, `after x w` the world that it leaves. Most primitives are in C, and Lean has no equation for them. Two kinds of
hypotheses speak of them:

* step by step (`run_ok`, `try_caught`…): "from this world, `attending` answers `false` and leaves that one";
* with a predicate `P` on worlds (`call_body`, `try_once`…): `Keeps P x` says that `P` stays true when `x` runs. `P` stands for "`fr` runs undisturbed, its variables are…, the list
  `r` holds…". `Steady`, `Leaves`, `Unwinds`, `Handles` and `Lists` gather what is asked of `P`. A signal can come at any time: `P` then is of the worlds from which none comes
  during the call.

That such a `P` exists is a trust in the C code, like its laws (`written`: a cell gives back what was written there); it is not proved.

Not covered: `callFuncS` (generators, a function that is traced…), captured variables, what `bindArgs` makes of keywords and `*args` (a hypothesis of `call_plain`), `finally`, `except*`, `raise … from …`, and the text of an exception
(`mkExc_class` says its class only). `excMatches` is a `partial def`: that a class matches is a hypothesis.

The mathematics and the translation by PastaLean are in another repository, which imports this file; nothing here needs Mathlib.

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
  `genLeave` were made for that). `evalPairs` took more than 100 s before and one second after. Try a function alone, with trivial bodies for the 76 others,
  before the whole block.
