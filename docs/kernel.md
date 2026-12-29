# The evaluator in the logic

What Lean knows of the functions that run a Python program, and what it does not. Code: `VM/Recur.lean` (order, equations of `M`), `VM/Value.lean` (`Res`, `M`),
`VM/Eval.lean` (the evaluator). Theorems: `VM/Kernel.lean`, `KernelExc.lean`, `KernelInt.lean`, `KernelLoop.lean`,
`KernelFinally.lean`, `KernelCalls.lean`, each after the one before. Tests: `LeanPythonTest/Recursion.lean`, `LeanPythonTest/Kernel.lean`.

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
* "it returns" cannot. It is proved by following the equations of a program up to its end, and for a loop by an ordinary induction on the number of turns that remain (`range_rule`,
  `list_rule`): `partial_fixpoint` says nothing of the end of a loop, the integer that `rangeLoop` counts down does.

A theorem that only says the first must say so in its statement. A statement `view x w = .ok a w'` says both.

## Proved on the functions that run

| In `VM/Kernel.lean` | |
|---|---|
| `quick_const`, `quick_loc`, `quick_unbound` | a constant; a local variable, read once; an unbound one goes on in `evalB`, which looks again |
| `args_ok` | the values of the arguments stand in the order of the source, each evaluated in the world that the one before has left |
| `args_err` | the first argument that raises ends the call, in the world that it has left; none of those after it runs |
| `append_eq` | `o.append(x)`: the receiver, then the argument, then `listPush` |
| `call_one_eq`, `len_list` | `len(x)`: the function, then the argument, then the size that is read |
| `expr_eq` | an expression as a statement |
| `body_next`, `body_left`, `body_err`, `body_ret`, `body_ret_err`, `body_end` | `bodyFrom`: a statement of a function runs to its end, returns from within, raises; `return e`; no statement left |
| `run_ok`, `run_err`, `run_too_deep`, `error_eq` | `runBody` and `bodyError`: after a value or an exception the depth, the position and the frame of the caller are written back, in worlds that the statement names; at the limit the body does not run |
| `depth_ok`, `depth_err` | the depth that is read then is the one of the caller, by the law of the primitive that writes it. Nothing such is proved of the frame and the position |
| `call_usual`, `call_plain`, `bind_positional`, `bind_defaults` | `callFunc`: the two quick ways in, and what `bindArgs` gives |
| `call_body`, `call_body_err` | **a call, from what its body does**: the same value or the same exception, the depth of the caller, and what the body made true still is. The body starts in `P` and ends in `P'`: it may change a list |
| `call_in`, `call_in_err` | the same, for a body that has to know its own depth, because it calls another function |
| `call_param` | `def f(p0, …, pk): return pi` gives the `i`th argument |
| `quick_loc_raises`, `call_unbound` | a variable without a value raises `UnboundLocalError`, and so does the call |

| In `VM/KernelExc.lean` | |
|---|---|
| `block_next`, `block_err`, `block_ret`, `block_end`, `ret_eq` | `execFrom`: the statements of a `try` or of a clause |
| `raise_exc`, `raise_exc_err`, `raise_again`, `toExc_instance`, `toExc_class` | `raise e`, `raise` |
| `try_next`, `try_ret`, `try_never` | nothing raised: no clause runs; nor when the body never ends |
| `try_caught`, `try_passes`, `try_raises` | the body raised: a clause ends it, none takes it, or a clause raises. The clauses begin from the world that the exception has left |
| `clause_hit`, `clause_miss`, `clause_all`, `clause_named`, `clause_none` | which clause runs |
| `append_stmt`, `append_after`, `append_arg_err` | `o.append(e)` as a statement; `e` may change the list before the append; when `e` raises nothing is appended |
| `try_once`, `write_then_raise` | **what was written before the exception stays, and the clause runs once** |
| `call_append_caught` | a whole call: `append`, `raise`, `except`, `append`, `return` leaves `l + [x, y]` |

| In `VM/KernelInt.lean` | |
|---|---|
| `cond_int`, `value_cmp_quick`, `value_cmp_general`, `compareOp_int` | the six comparisons of integers |
| `cond_loc_int`, `cond_not`, `cond_and`, `cond_or` | a variable, `not`, `and`, `or` as a condition; the second operand is looked at only if the first does not decide |
| `if_eq`, `if_err`, `if_skip`, `elif_eq` | the condition once, then the block that it chooses and no other; `elif` is an `if` alone in the `else` |
| `value_arith`, `assign_arith`, `aug_quick`, `aug_mult`, `binop_int`, `augment_int`, `value_neg` | `+`, `-`, `*` and `-x` on integers |
| `setInt_in_place`, `setInt_new` | the two ways that a variable takes an integer |
| `does_loc`, `does_if`, `does_assign`, `does_step`, `does_body`… | `Does A x a B`: a program followed statement by statement (below) |
| `call_does`, `call_three_ways` | a whole call: `if`, `elif`, `else`, one operation in each |

| In `VM/KernelLoop.lean` | |
|---|---|
| `range_end`, `range_goes`, `range_stops` | one turn of `rangeLoop` |
| `range_rule` | **an invariant `I k`, kept by each turn: the loop ends, after exactly `n` turns, with `I n`**; `n = 0` included |
| `range_rule_any` | the same for a body that may leave the loop by `break`, `return`, an exception, or never end |
| `list_rule` | the loop over a list that the body leaves as it is |
| `does_for_range`, `does_for_break`, `does_for_return`, `does_for_list` | the statement `for`, with its `else` |
| `weighted_over` | a whole call: `if`, a loop over a range, an accumulator; the value is `n * abs(x)` for all integers `x` and `n` |

| In `VM/KernelFinally.lean` | |
|---|---|
| `finally_left`, `finally_passes`, `finally_drops`, `finally_replaces`, `finally_never` | one theorem for each way out: after a value; after an exception, when the block runs to its end, leaves by `return`, `break`, `continue`, or raises; what never ends |
| `finally_runs` | **on every way out the block runs once, from what stands before it, and its writes are there**; the statement ends as what stands before `finally`, or as the block if this one leaves or raises |
| `try_left`, `try_through`, `try_bare`, `try_clause` | the ways out of the body, `else` and the clauses: `return`, their end, an exception that no clause takes, a clause that ends or raises |
| `call_finally_return`, `call_finally_raise` | whole calls: `return` in the body, `raise` in the handler; the list has the write of the body and that of `finally` |

| In `VM/KernelCalls.lean` | |
|---|---|
| `call_expr`, `call_arg_err` | `f(…)`: the function, the arguments from left to right, then `callFunc` on these very values; an argument that raises |
| `glob_found`, `item_eq`, `does_len` | a global or built-in name, `o[i]`, `len(o)` for a list |
| `ends_enter` | a call, from what its body does, by a value or an exception, as `Does` or `Raises` |
| `call_test`, `call_test_raises` | **a function that calls another one**: `rows[0].append(mutate(rows[0]))`, `return len(rows[0])`: the list itself is passed, both appends are there, in that order; an exception goes through both frames, and the append of the caller is not made |
| `mutate_returns`, `mutate_raises` | the function that is called: one append, then `return` or `raise` |
| `call_twice` | the second call sees what the first has done |
| `range_instantiate`, `range_any`, `does_range`, `call_weighted` | the call `range(n)`, and `weighted_over` with it |

### Which path the compiled code takes, for two integers

| Program | Path | |
|---|---|---|
| `if a < b`, `while`, `not`, `and`, `or`, `x if a < b else y`; the six comparisons | quick: `evalCond` compares the integers | `cond_int` |
| `a < b`, `a > b`, `a == b` as a value | quick: `evalB` | `value_cmp_quick` |
| `a <= b`, `a >= b`, `a != b` as a value | general: `setPos`, `compareOp` | `value_cmp_general` |
| `v = a + b`, `-`, `*` | quick: `execB`, then `setInt` | `assign_arith` |
| `a + b`, `-`, `*` within an expression, after `return`, as an argument | quick: `evalB` | `value_arith` |
| `v += e`, `v -= e` | quick: `execB`, then `setInt` | `aug_quick` |
| `v *= e` | general: `setPos`, `augment`, `binop`, `builtinOp`, `primOp`, `intOp`, then `setLoc` | `aug_mult` |
| `-x` | general: `evalRare`, `setPos`, `unop` | `value_neg` |
| `for i in range(n)` | `rangeLoop`, which counts; no iterator is made | `does_for_range` |
| `for x in l` (a list) | `listLoop`, which reads the list again at each turn; no iterator is made | `does_for_list` |

A small and a large integer are the same `Int` in the logic, and take the same path in the evaluator, but for one choice: `slotIntPrim`, in C, writes a small integer over a small one
that nothing else holds, and says no to all others; then `slotSet` puts a new object. That the runtime adds and compares large integers as `Int` does (GMP) is trusted.

## How the runtime is spoken of

`says x w` is the outcome of a primitive from the world `w`, `after x w` the world that it leaves. Most primitives are in C, and Lean has no equation for them. Three kinds of
hypotheses speak of them:

* step by step (`run_ok`, `try_caught`…): "from this world, `attending` answers `false` and leaves that one";
* with a predicate `P` on worlds (`call_body`, `try_once`…): `Keeps P x` says that `P` stays true when `x` runs. `P` stands for "`fr` runs undisturbed, its variables are…, the list
  `r` holds…". `Steady`, `Leaves`, `Unwinds`, `Handles` and `Lists` gather what is asked of `P`. A signal can come at any time: `P` then is of the worlds from which none comes
  during the call;
* with a predicate on what the variables hold too: `Slots fr P`, where `P σ` says that `fr` runs undisturbed and that its variables hold `σ`. It gathers the laws of the primitives
  that read and write a variable. A variable may be written over when what it held is `light` (an integer, a text, no value…): the end of an object can run code.

`Does A x a B`: from every world where `A` is true, `x` **ends**, with the value `a`, where `B` is true. It is said of an expression, a statement, a block, a body; `call_does` makes a
theorem on `callFunc` of one on the body. `Raises A x e B` is the same for the exception `e`, and `Ends A x o B` for either.

A function that calls another one has to know its depth, to say that there is room for one more. `Steady`, which lets the depth be written, cannot say it: `Still` is `Steady` without
what a call writes, and what follows a program asks only for `Still`. `Enters` gathers what a call needs from `callFunc` to the body and back; its `R` is what the caller had, and
has again. `Lent` adds that the first variable of the frame is the list of the caller, and `Owns` says what the caller has.

**A law must be one that a real machine can keep.** `Lists.push` speaks of a list of fewer than 131,072 items (from there on `listPush` asks for memory, and may be refused it) and of
values that `Fit` allows; the laws of `Slots` that write, of values that `Fit` allows. Without such a bound, one world where the list holds `l` would give one with a list of any length:
no `P` of a real memory has that, and the theorems would speak of no run. Whoever uses them shows that each value written fits. `LeanPythonTest/Kernel.lean` checks that a `P` which
bounds the list, or what the variables hold, still satisfies the laws. Three laws are asked of every world, not only of those where `P` is true: `written` and `taken` (a cell gives back
what was just written there), and `calm` (what ends a frame leaves the depth as it was). `endFrame` may run finalizers: `calm` then trusts that they end and put the depth back.

That such a `P` exists is a trust in the C code, like its laws (`written`: a cell gives back what was written there); it is not proved.

Not covered: `callFuncS` (generators, a function that is traced…), captured variables, what `bindArgs` makes of keywords and `*args` (a hypothesis of `call_plain`),
`except*`, `raise … from …`, the text of an exception (`mkExc_class` says its class only) and its context (`raise_exc` says that `setContext`, a `partial def`, is called), `while`, a
loop over another object than a range or a list, a loop that goes over the variables of a tuple, arithmetic on `bool` and `float`, the other operators.
That the class of an exception matches (`excMatches`, which has an equation) is a hypothesis still. A function that calls itself is not covered: the theorems on calls ask for what the called function
does, which for a recursion needs an induction.

**`range(n)`** is followed from the name to the function that `range.__new__` holds, through `callHook`, `callAny` and `instantiate`. What is asked of the worlds (`Ranges`): `callHook` holds
`callAny`, which an `initialize` puts there, and the record of the class is the one of the interpreter; `LeanPythonTest/Kernel.lean` reads that record and finds each fact true.
The function is `checkedNew rangeT Containers.rangeNew` (`Obj.lean`, `Containers.lean`), and `range_made` says that it gives `range(0, n)`: that is proved, no longer asked. What is asked is `Ranges.fn`,
that the record of `range.__new__` holds this function. It is a fact of the same kind as the others of `Ranges`, except that no test can read it (functions have no equality): the test runs the
function of the record on 0, 1, 3, -5 and 10^30. What `consArr` gives, which is C, stands in its type.

## Dicts

`KernelDict.lean` speaks of `Dict` itself (`VM/Value.lean`) and of the functions that run for `d[k]`, `d[k] = v`, `del d[k]`, `k in d` and `len(d)`. The keys are texts and integers
(`plain`): their hash and their `==` run no code of Python. `pairs d` is what a program sees: the keys and values in order, without the erased places.

| In `Dict` | |
|---|---|
| Lean, with equations | the columns `vals`, `ks`, `live`; `push`, `eraseAt`, `rebuild`, `foldEntries`, `skip`, the slow branch of `setAt`, `keyEqFast`, `findFast`; `findIn` (its first look), `hashV`, `getitem`, `contains`, `dictGetR`, `dictSetH`, `dictSetR`, `dictDel`, `setitem`, `delitem`, `lenOne` |
| Lean without equations (`partial def`) | `findIn.go`, the search that goes on with `==`; `Dict.find`; `eqv` |
| C | the bytes of `tab` (hashes and table) and all that reads them; the hash of a text; the writes in place of `setAt` and `modDict`; `hasAt`, `dictGrowth` |

**Proved on the columns**: a new key goes last and nothing else moves (`push_pairs`, through every rebuild); a new value takes the place of the old one (`set_pairs`, no hypothesis on C); an
erased key goes, the others stay in order (`erase_pairs`); a key taken out and written again goes last (`put_drop`). `Cols`, what they keep true, holds for the empty dict (`cols_empty`).

**Proved in the evaluator**, in worlds `Kept D l` where the cell holds a dict with the pairs `l`:

| | |
|---|---|
| `does_getitem`, `does_contains`, `does_dict_len` | the value of the key, whether it is there, the number of pairs; the dict is as before |
| `raises_getitem`, `raises_delitem` | a key that is not there: an exception of the class `KeyError`, and the dict is as before |
| `does_setitem`, `does_delitem` | the pairs become `put l k v`, `drop l k`; `look_put`, `look_drop`, `keys_put`, `keys_drop` say what this is for the other keys and for the order |
| `does_again` | `del d[k]` then `d[k] = v`: `drop l k ++ [(k, v)]` |
| `sub_eq`, `assign_sub_eq`, `del_sub_eq`, `in_eq` | the same written in a program: the dict, the key and the position, then these functions |

What they rest on, each in the statement:

* `Tables T Fit`: `T d` says that the bytes of `d.tab` are the right table of the keys. Then the search in C finds the place of the key, none, or answers `unsure`. This cannot be proved: Lean does
  not see these bytes. `Fit` is what the run may put in a dict.
* `Dicts r T Fit Easy D`: the laws of the cell `r` (read, write, `hasAt`, room, `KeyError` made elsewhere). `odd`: after `unsure` (a text and an integer with the same hash) the loop finds the same
  place. `Easy` is for the old value: letting it go runs no `__del__`. The bounds (fewer than 0x7FFC pairs before a write) are there because no memory keeps such laws without end.
* these laws do not contradict each other (`KernelModel.lean`). `Laws` says them of any machine; `dicts_iff`: of the interpreter, they are `Dicts`, no more and no less
  (`Attrs`, `fields_iff`: the same for `Fields`, below);
  `Model.joint_witness`: there is a machine and a state of it where all hold at once for two dicts with whatever pairs, two names of the first and one of the second, each staying as it is
  when the other is written. `Easy` is needed there too: the end of an instance empties the dicts. This says nothing of the interpreter, whose operations are in C: that `D` holds in a real world
  is for the user of the theorems, as for lists.
* `LeanPythonTest/Dict.lean` tries the parts that a test can see on 16000 states of real dicts (erased places, rebuilds, `popitem` at the front, equal hashes).

**Outside**: a key with its own `__hash__` or `__eq__`. `Keyed` asks `plain` of every key of the dict, and `plain (.obj ..)` is `false`: no instance can meet it. The test shows why: with such a key
in the dict, `d["a"]` gives a value although no key is `"a"`, and code of Python runs. `True` is outside too, because it is found under `1`.

Why these three stay `partial`: `findIn` and `find` are in `Value.lean`, before the order of `Recur.lean` that `partial_fixpoint` needs, and their loops follow a table that Lean does not
see, so no measure decreases. `eqv` calls `richcmp` and `primCmp`, which call it back through `recurse`, `allEntries` and `findIn`: each needs its lemma of monotonicity first. For the keys above
`keyEqFast` answers, and `eqv` is never called.

## Attributes of an instance

`KernelAttr.lean`: an instance of an ordinary class has its attributes in a dict, and what a program sees of them are the pairs of that dict (`Kept`). In the evaluator that runs:

| | |
|---|---|
| `does_attr`, `does_fetch` | `x.n` is the value that the name has; nothing changes |
| `does_store`, `does_assign_attr` | `x.n = e`, for a name that is there: `put l (key n) v`, in place or by a write in the cell |
| `does_aug_attr` | `x.n += e` on integers: the object is evaluated once, then read, then `e`, then the write |
| `ends_method` | `x.m(…)`: the function of the class, whose first argument is the object itself; it ends as the function does |
| `ends_attr` | `x.n` where the class has a property: its getter, once, with the object; the same end |
| `value_ends`, `value_call`, `value_read` | the getter `self.calls += 1; self.seen = len(self.cell); self.cell.append(7); if self.fail: raise …; return self.cell`, whole: by the value (the list itself) or by the exception, the attributes are `counted` and the list has a 7 more; the same read from Lean by `handRead` |

They rest on `Fields`, besides `Dicts`: what the C code answers for a class with no `__getattribute__` or `__setattr__` of its own that has nothing by the names used, and for a dict where the
name is there. `LeanPythonTest/Attr.lean` tries them on 2400 states. How `ValueError(…)` is made is not followed (`Throws`). `Inside` says that writing an attribute leaves the list as it is, and
the other way round.

A name that is not there yet (`KernelInit.lean`): `does_putAttr_new`, `does_store_new` add the pair at the end, whether the dict began with the keys of its class (`nextIs`, then `fill`) or not
(`push`, `learn`, `shareIn`). That `nextIs` says true only of the right key is proved (`nextIs_key`), since the comparison of addresses gives equality. `init_ends`, `init_call`:
`self.cell, self.fail, self.calls = cell, fail, 0; self.seen = None` leaves the four attributes in this order (`fresh`), with which `mixed_call` can begin (`fresh_before`). `Adds` says what is asked
besides `Fields`; `Model.init_witness`: it holds somewhere, with all that `init_call` asks.

**Outside**: `del x.n`, `__slots__`, a class with `__getattr__`, other descriptors, an attribute that hides a method.

## A whole program: `mixed`

`KernelMixed.lean`: `total = weighted(xs); d["a"].append(total); y = gate.value; return len(d["b"]), y is d["b"]`, where `weighted` is a loop on any list of integers and `value` the getter above.

| | |
|---|---|
| `weighted_ends`, `weighted_call` | the loop ends and gives `weight ns ns.size`, the sum of `(k + 1) * ns[k]`; by induction on what is left, for any length |
| `mixed_ends` | the body, for any `weighted` that gives an integer and changes nothing, and any property that ends, by a list or by an exception, whatever it did (`l'`, `h'`) |
| `mixed_call` | the whole program from `callFunc`: `a` has the sum more, `e` (the list of the instance) then a 7 more, `calls` is one more, `seen` the length that `e` had; the value is `outcome`: `(len(b), e is b)`, or the exception, with the same state |
| `mixed_shared`, `mixed_apart`, `mixed_beside`, `mixed_own` | what this says when `a = b = e`, when `e = a` and not `b`, when `e = b` and not `a`, and when the list of the loop is written too |
| `handed_ends`, `handed_call` | the same end for a program in Lean that has the sum already and hands `gate.value` to the interpreter (`handed`); in the second the getter runs, and what is asked of the worlds where the translation runs is `Asks` |

What the lists hold is a function of the cell (`Heap`), so nothing is asked of `xs`, `a`, `b` and `e` but what they hold at the start: they may be one list or four. The hypothesis `Opened` says which
frames open and which laws hold in them. `Any` says each law of any machine, `opened_iff` and `asks_iff` that for the interpreter they are the same, and `Model.witness` that they hold together, with a
world to begin with, for any contents within the bounds, any of these arrangements and both ends. As for dicts, this shows that the statement is not empty, not that the interpreter has these laws.
`LeanPythonTest/Mixed.lean` compares the program, and `handed`, with what the theorems say, for the 15 arrangements.

## New cells

`KernelNew.lean`. What is told of a memory is a `Stock`: the variables of a frame, what the lists and the dicts hold, by their names, and which cells live. `News` is the law of a new cell, on `mkU`: it is
**none of those that live**, it holds what it was given, and the others are as they were (`Stock.list_old`, `Stock.dict_old`). Which one it is, the memory chooses: so `Makes P s x Φ` says that `x` ends
by some value, with some stock, of which `Φ` is true.

| | |
|---|---|
| `makes_ints`, `makes_two` | `[2, -1, 4]`, `{"a": x, "b": y}` in a program: a new list, a new dict with these pairs in this order |
| `makes_newObj`, `makes_instance` | `C(x, y)`, from `callV` to `callAny`, `instantiate`, `newObj` and `__init__`: a new instance, whose dict is new and empty when `__init__` gets it (`Classes`: what is asked of the class) |
| `fills_call`, `mixing_call` | what `init_call` and `mixed_call` say, in these words; the frames of the calls are asked of the stocks where the call is made, and of the lists that live only |
| `run_ends` | the body of `run(shared, fail)`, which makes two lists, the instance, the list and the dict of the call, calls `mixed` in a `try` with `except ValueError`, and gives `(out, raised, a, b)`: for each of the four cases, with nothing asked of the lists, since they are new |

`live` is about names, not addresses: a cell that ended gives its address to a new one, and then nothing in the program can compare the two. `KernelNewModel.lean`: the same laws for any machine
(`runner_iff`, `fills_iff`, `mixing_iff`), and `Model.run_witness`, a machine where all that `run_ends` asks is true, **if** there are as many cells as integers: the logic does not know that `U` has two
elements. `LeanPythonTest/Run.lean`: the shape of the code, `Classes` field by field, 3000 cells that live together, and `run`.

**Outside**: the call of `run` itself (`run_ends` begins in its frame), `except … as exc`, `exc.args`, `print`, `assert`, other displays (`[*a]`, `{**d}`, sets, more than two keys), other ways to
make an instance (`__new__`, `__slots__`, `__del__`, a metaclass). `Dict.find`, a `partial def`, is asked to find (`Shows.find`).

## Lists that hold lists

`KernelRows.lean`. The heap says what each cell holds, and a list may hold any list, itself included: a graph is a heap, and nothing is unrolled.

| | |
|---|---|
| `does_at`, `out_at` | `rows[i]` for any integer: the element itself (`spot` says which), or `IndexError` |
| `row_append` | `rows[i].append(v)`: the cell at this place has one more, every other cell is as it was; `v` may be a list, the same one too |
| `left_right`, `row_other` | `rows[i].append(v); return rows[j]`: the write is seen at `j` exactly when the two places have the same cell, whatever they hold |
| `own_cycle`, `two_cycle` | after `a.append(a)`, after `a.append(b); b.append(a)` |
| `makes_apart`, `makes_twice` | `[[], []]` makes two inner cells, which are not the same; `[[]] * 2` makes one, twice |
| `held_iff`, `Model.held_witness` | the laws of `left_right` for any machine, and one where they hold, for any heap |

**Outside**: `del rows[i]`, `rows[i] = x`, slices, an index beyond 64 bits (another message), comparison and `repr` of a cycle. `makes_twice` asks that a list that lives holds what the stock says; no
witness joins this with `News` yet.

`KernelResume.lean` says how a program in Lean hands a call to `callFunc` and goes on: `docs/resume.md`.

The mathematics and the translation by PastaLean are in another repository, which imports these files; nothing here needs Mathlib.

## What still has no meaning in the logic

* `partial def` that remain and that the evaluator calls: `closeGen`, `stepSub`, `setContext`, `splitExc`, `importModule`… Their results are unknown constants. A proof that meets
  one of them stops there; it does not become wrong.
* functions reached through a cell (`callHook`, `attendHook`, built-in functions kept in values): what the cell holds is a hypothesis on the world. The body of a function made in an
  `initialize` cannot even be named.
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
