# The evaluator in the logic

What Lean knows of the functions that run a Python program, and what it does not. Code: `VM/Recur.lean` (order, equations of `M`), `VM/Value.lean` (`Res`, `M`),
`VM/Eval.lean` (the evaluator). Theorems: `VM/Kernel.lean`, `KernelExc.lean`, `KernelInt.lean`, `KernelLoop.lean`,
`KernelFinally.lean`, `KernelCalls.lean`, each after the one before. Tests: `LeanPythonTest/Recursion.lean`, `LeanPythonTest/Kernel.lean`.

A `partial def` is a name without a meaning in the logic: nothing can be proved of it. The 83 functions of the evaluator, which call each other, are now ordinary definitions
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

**Which exception it is, the world decides.** The interpreter makes a new object at each `ValueError(…)`. The theorems that make one (`write_then_raise`, `call_append_caught`, `mutate_raises`, `value_ends`…,
through `Throws`) say so since 29 December 2026: there is an exception, and this is what is known of it. Until then they named it before the call, for all the worlds of `P`, which the interpreter cannot meet
("Laws that give one value for many worlds", below).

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
| `run_in`, `run_in_err` | the same for whatever opens a frame and runs its body, however the arguments were put in their places |
| `push_defaults`, `bind_completed` (`VM/KernelDefaults.lean`) | a call that leaves out the last arguments: `bindArgs` adds the last values that `def` has kept, in their order, **the same objects each time** |
| `told_goes_short`, `pick_call` (same file) | such a call, from what its body does with the completed arguments: the premise and the conclusion are those of `told_goes` for a call that gives them all. Keywords, `*args`, captured variables: not covered |
| `makes_def`, `def_ends`, `module_ends`, `Left.found`, `module_holds`, `loaded_finds` (`VM/KernelDef.lean`) | **the body of a module of `def`s ends**, by `None`, from the first statement to the last, and what it leaves: for each `def` a cell that none of those before has; and where the body ends, each name finds its own function, whose cell holds the code of the `def`, its defaults, its annotations, the names of the module and the built-in names (`module_holds`). `Facts.loaded`: so the names and the bodies that the theorems on calls ask for (`Finds`, `funcs`) are those that the body has made. The laws (`Any.Loads`) speak of one new cell, of one write of a name and of what a cell that was made holds, not of the run; they hold together in a model (`Model.loads`), for the codes of a given list. Not proved: that the laws of the calls (`Ground`) hold in the world where the import ends; anything of the import before and behind the body (`importModule`, `sys.modules`, the parser, the compiler); a module with anything but `def`s at its top (the row after the next one has constants and a docstring), or with a `def` that the rows `Header.Plain` and `Topmost` leave out: a default or an annotation that is no constant (the next row has annotations), a default of a parameter by name only, a name defined twice or that is there before |
| `note_ends`, `makes_alias`, `noted_ends`, `noted_holds` (`VM/KernelNote.lean`) | **the same with annotations that make objects**: `int`, `list[int]`, `dict[str, list[int]]`, `tuple[int, ...]`, nested as one likes. The body of the module ends by `None`; each name finds a function whose cell holds the code of the `def` and, for its annotations, what the text says (`Worth`): the object that a name finds, or, for `X[Y]`, an instance of `types.GenericAlias` whose cell holds the class `X` and what `Y` has given. That each is a new one is said by `makes_alias`, not by `noted_holds`: two annotations with one alias would fit its conclusion. Which cell, nothing says before the import, so this is a relation, and a law that names the cell is refused (`one_alias_refused`). `list[int]` is followed in the evaluator, `getitem`, `clsAttr`, `callKw`, `mkAlias`, `newObj`; `getattr?` on a class is `objAttr` (`seek_look`), where the class `type` is as it is made (the law `type_`). **The collector**: an alias counts one object (`Gc.tick`). The count only leaves a note, and a collection comes where the interpreter looks up from the program (`runPending`); so none runs while there is room, and the theorem asks that `left` is not less than the aliases of the module. `left` is 1023 at most, and anything from 0 on, by what ran before the import; where there are more aliases, it says nothing. An alias that costs nothing is refused (`free_alias_refused`). The laws hold together, with those of `Loads` (`Model.notes`). Not proved, beside what the row above leaves out: `X \| None` (`binHook`), an attribute (`m.T`), `Optional[int]` and `List[int]` of `typing`, which are no classes, `list[*T]`, `type[X]`, a class that the module makes itself, and a `def` that takes a name read by an annotation |
| `writes_ends`, `items_end`, `items_hold` (`VM/KernelConst.lean`) | **the same with constants and a docstring** among the `def`s, in any order: `limit = 3` is one statement, `__doc__ = "…"` the same one over the `None` that a new module has. The body ends by `None`; each `def` finds its function, as above, and each constant its value: `None`, a truth value, an integer, a float, a text, bytes, a complex number, a tuple of any constants. `__all__ = ["one", "two"]` too: the name finds a list that was made there, and at the end of the body it still holds what the text says. A value that is computed when the module runs, two names at once are left out. It supposes the laws of `Any.Listed` besides, which hold together with the others (`Model.items`, in any type that has room for the memories of its machine, `World` if it has: that it has is not proved, nor can it be, for Lean does not say what `World` is); what is said of a module of `def`s alone does not |
| `raised_while_rule`, `raised_while`, `fill_call` (`VM/KernelFill.lean`) | **a loop that an exception ends**: `while i < n: xs[i] = i; i += 1`, from the call to its end, for every list whose items end without code, every place `i` of it or its end, and every integer `n`: the list with its places written, or, where `n` is more than the length, a new `IndexError` that comes out of the loop and of the call, after every place from `i` to the end was written, and nothing beyond (`Stock.fill_at`) |
| `added_call` (`VM/KernelFill.lean`) | `n = a + b; n += b; return n`, from the call, for integers of any size: a witness for an assignment and for `+=`. That a big integer has another form in memory is no part of the logic: `LeanPythonTest/Fill.lean` tries the places where it changes |
| `endless` (`VM/KernelGround.lean`) | **the laws have no last cell**: from a world that they tell, the machine makes as many lists as one likes, in different cells, all new and all alive at the end. So a machine with a finite memory obeys them only where they tell none of its worlds. See "What the laws say of memory" |
| `module_reaches`, `ends_module`, `goes_module`, `raised_module_arg` (`VM/KernelModule.lean`) | **`m.f(…)`** for a module: the module, its function, then the arguments, then the call. What an argument does to `m.f` comes too late; an argument that raises ends all of it |
| `does_module_attr`, `fetch_module` (same file) | `m.x`. Not `None`, nor a name that the module has not (its `__getattr__`), nor `__dict__` and `__class__`: `getattr` answers for these |
| `relay_call` (same file) | `def relay(x): return m.f(x)` does what `f` does, whose names are those of its own module |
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
| `compareOp_whole`, `value_cmp_bool`, `cond_bool`, `does_cmp_bool`, `does_value_bool` (the last two in `VM/KernelText.lean`) | the six comparisons of a bool and an integer, or of two bools: those of their numbers, `True` is 1 and `False` 0; nothing else is read or written. Instances of a class that inherits from `int`: not covered, they go to `richcmp` |
| `cond_loc_int`, `cond_not`, `cond_and`, `cond_or` | a variable, `not`, `and`, `or` as a condition; the second operand is looked at only if the first does not decide |
| `compareOp_text`, `value_cmp_text`, `cond_text`, `does_cmp_text`, `does_value_text` (`VM/KernelText.lean`) | `==` and `!=` of two texts, whatever form each has (`docs/texts.md`): what they hold is compared, as a value and as a condition, and no code of the program runs. Not `<`, nor a subclass of `str` |
| `contains_text`, `does_in_text`, `does_value_in` (`VM/KernelText.lean`) | `x in t` and `x not in t` for two texts, whatever their forms: a bool that depends on the two texts and not on the world, which stays as it is; no code of the program runs. *Which* bool is `textIn`: for a text with a mark a search written in Lean, else one in C (`memmem`), of which nothing is proved. It is tried |
| `divide_spec`, `divide_only`, `binop_div`, `does_div`, `does_assign_div`, `does_aug_div` (`VM/KernelDivide.lean`) | `x // y` and `x % y` for two integers and `y` not 0, as a value, in `v = x // y` and in `v //= y`: `x = y * q + r`, `r` between 0 and `y` on the side of `y`, and no other pair has this. The way by which `x % y` gives the object `x` itself for large integers is in it (`modGives_same`) |
| `binop_div_zero`, `out_div_zero`, `out_assign_div_zero`, `out_aug_div_zero`, `told_div_zero`, `told_raise` (same file) | by 0: both operands are evaluated, then a new `ZeroDivisionError` with the text of CPython 3.12 (`divText`: one for `//`, one for `%`); the variable of `v //= 0` holds what it held, and the memory is as it was. That the name `ZeroDivisionError` leads to a class is asked, as for `IndexError`. Not of a bool, nor of a subclass of `int` |
| `sizeOk_small`, `does_sizeOk`, `does_textRoom` (same file) | `sizeOk` does nothing up to 2 MB, in every world, without a hypothesis (`textRoom` first looks at the text, at any size); above, it goes on, or raises `MemoryError` (`OrMemory`). `does_textRoom` has a hypothesis at any size, `Roomy P`: the question to the system (`sizeOk.tryRoom`), and looking at what a text will take (`textGrowth`), keep what is told of the world; `does_sizeOk` asks the first alone |
| `does_add_text`, `does_value_add` (same file) | `a + b` for two texts: a text that holds the one, then the other, or `MemoryError`; no code of the program runs. `binop` also with `inplace`; not a subclass of `str` |
| `does_aug_text`, `view_toBaseIO` (same file) | the statement `s += t`, `s` a variable: it holds the one, then the other; or `MemoryError`, and then **it holds what it held**: the evaluator lets go of the text so that it can grow in place, and puts it back. Asked for: what makes that exception (`outOfMemory`) changes nothing of what is told, once the exception is taken; and `Roomy`. (When a function has run often, CPython 3.12 clears the variable there and stops when the program reads it: `tests/conformance/memory_append.py`) |
| `truthy_text`, `cond_loc_text` (same file) | `if s:` for a text of either form: the answer depends on the text alone. `lenOpt` ends by `termination_by`, and has an equation: it was `partial` |
| `strip_text`, `told_text_method`, `does_strip`, `does_strip_of` (`VM/KernelStrip.lean`) | `s.strip()`, `lstrip`, `rstrip` of a text, and with `None` or a text of characters: a text, the same from every world; what is told of the world stays, and no code of the program runs. *Which* text is not said: for ASCII its ends are found in C. With characters given, neither text may have a mark (`StripBy`): `swapped` runs then, which is `partial`. Asked for: `Facts.TextMethod`, `Signed`, `Holds`, as for `list.pop` |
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
| `list_rule_any`, `list_rule_changed` | the loop over a list that **the body may change**: `L k` is what the list holds before the turn `k`, where the item is read; the loop ends at the first `k` that is not below the length of `L k`. The first also for a body that leaves the loop (`break`, `return`, an exception), and `continue` in both. `does_for_list_break`, `does_for_list_return`: the statement around it |
| `iter_rule_any` (`VM/KernelIter.lean`) | `for x in it` **for any iterator**, from what it answers each time it is asked: an item, its end, or an exception, which is then the outcome of the loop |
| `dict_rule_any`, `does_for_dict`, `raises_for_dict`, `getIter_dict` (same file) | `for k in d` for a dict: the keys that it has at the start, in their order, each once. The body may write values (`Stand.written`: nothing moves). If it changes how many keys there are, the next turn raises, also where no key was left: `told_next_resized`, a new `RuntimeError`, "dictionary changed size during iteration". Not told: a body that removes one key and adds another in the same turn, an `OrderedDict` |
| `does_for_range`, `does_for_break`, `does_for_return`, `does_for_list` | the statement `for`, with its `else` |
| `weighted_over` | a whole call: `if`, a loop over a range, an accumulator; the value is `n * abs(x)` for all integers `x` and `n` |

| In `VM/KernelFinally.lean` | |
|---|---|
| `finally_left`, `finally_passes`, `finally_drops`, `finally_replaces`, `finally_never` | one theorem for each way out: after a value; after an exception, when the block runs to its end, leaves by `return`, `break`, `continue`, or raises; what never ends |
| `finally_runs` | **on every way out the block runs once, from what stands before it, and its writes are there**; the statement ends as what stands before `finally`, or as the block if this one leaves or raises |
| `try_left`, `try_through`, `try_bare`, `try_clause` | the ways out of the body, `else` and the clauses: `return`, their end, an exception that no clause takes, a clause that ends or raises |
| `Raised`, `Goes`, `raised_raise`, `goes_clause`, `goes_finally` | the same where **the world decides which exception it is**: `Raised A x E` says that `x` raises some `e`, and `E e t` what is true of it where it ends |
| `call_finally_return`, `call_finally_raise` | whole calls: `return` in the body, `raise` in the handler; the list has the write of the body and that of `finally` |

| In `VM/KernelCalls.lean` | |
|---|---|
| `call_expr`, `call_arg_err` | `f(…)`: the function, the arguments from left to right, then `callFunc` on these very values; an argument that raises |
| `glob_found`, `item_eq`, `does_len` | a global or built-in name, `o[i]`, `len(o)` for a list |
| `ends_enter`, `goes_enter` | a call, from what its body does, by a value or an exception, as `Does` or `Raises`; as `Does` or `Raised` |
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
| `a == b`, `a != b` for two texts | general: `setPos`, `compareOp`, which answers before `richcmp` | `value_cmp_text`, `cond_text` |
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

**`range(n)`** is followed from the name to the function that `range.__new__` holds, through `callAny` and `instantiate`. What is asked of the worlds (`Ranges`): the record of the class is the one of the interpreter; `LeanPythonTest/Kernel.lean` reads that record and finds each fact true.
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
| `value_ends`, `value_call`, `value_read` | the getter `self.calls += 1; self.seen = len(self.cell); self.cell.append(7); if self.fail: raise …; return self.cell`, whole: by the value (the list itself) or by some exception, new or not, of which `E` tells, the attributes are `counted` and the list has a 7 more; the same read from Lean by `handRead` |

They rest on `Fields`, besides `Dicts`: what the C code answers for a class with no `__getattribute__` or `__setattr__` of its own that has nothing by the names used, and for a dict where the
name is there: C finds it, or gives up where a key is an integer with the same hash. `LeanPythonTest/Attr.lean` tries them on 2400 states. `Throws` says of `ValueError(…)`: some exception, which the world decides (`raising_of` proves it). `Inside` says that writing an attribute leaves the list as it is, and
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
| `mixed_call` | the whole program from `callFunc`: `a` has the sum more, `e` (the list of the instance) then a 7 more, `calls` is one more, `seen` the length that `e` had; the value is `outcome`: `(len(b), e is b)`, or nothing, and then an exception of which `X` tells, with the same state |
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
| `run_ends` | the body of `run(shared, fail)`, which makes two lists, the instance, the list and the dict of the call, calls `mixed` in a `try` with `except ValueError`, and gives `(out, raised, a, b)`: for each of the four cases, with nothing asked of the lists, since they are new; the exception is a new one, the clause takes it, and those that the caller had are as they were |

`live` is about names, not addresses: a cell that ended gives its address to a new one, and then nothing in the program can compare the two. `KernelNewModel.lean`: the same laws for any machine
(`runner_iff`, `fills_iff`, `mixing_iff`), and `Model.run_witness`, a machine where all that `run_ends` asks is true, **if** there are as many cells as integers: the logic does not know that `U` has two
elements. `LeanPythonTest/Run.lean`: the shape of the code, `Classes` field by field, 3000 cells that live together, and `run`.

**Outside**: `except … as exc`, `exc.args`, `print`, `assert`, other displays (lists: next section; `[*a]`, `{**d}`, sets, more than two keys), other ways to
make an instance (`__new__`, `__slots__`, `__del__`, a metaclass).

## A list that a program makes

`KernelDisplay.lean`: `[e1, …, en]`, any number of items, each of which may write in the lists that live or make others.

| | |
|---|---|
| `Items` | the items from left to right, each in the memory that the one before leaves: `Items.nil`, `.cons`, `.does`, `.reads` |
| `makes_display`, `told_display` | the display: a cell that is none of those that live once the items are there, with these values in this order; the others hold what they held, and one object less can be made. From `Ground` alone |
| `makes_none` | `[]` |
| `raised_display` | an item raises: what those before it wrote stays, those behind it do not run, no list is made |
| `line_call` | `def line(a, b, …): return [a, b, …]`, from `callFunc`, for any number of arguments |
| `Model.one_cell_refused`, `Model.loud_item_refused` | two altered laws, "the new list is always this cell" and "an item may have a finalizer", are refused: then nothing is told of any world that can make two lists, or one |
| `Model.lists_joint`, `Model.lists_world` | `Ground`, `Stands`, `Hosts`, `Writes`, `Cuts`, `Holds` and `Ranged` hold together, on one machine and in the same worlds; and a module with `line`, `store` and `last`, with a world to begin with (`KernelLists.lean`). The names of the cells are asked to be apart, `list` to be a class |

An item is read by `eval`, an operand by `quick evalB`: they are the same but for a variable (`eval_quick`). `LeanPythonTest/ListMade.lean` tries the laws on the real operations; `tests/conformance/list_display_order.py` is compared with CPython.

**Outside**: `[*xs]`, a comprehension, an item whose end runs code, and more than the 1023 objects that `left` counts.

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

**Outside**: `del rows[i]`, slices, `rows[i] = x` (next section), an index beyond 64 bits (another message), comparison and `repr` of a cycle. That what `makes_twice` asks
goes with `News`: `told_twice`, below.

`KernelResume.lean` says how a program in Lean hands a call to `callFunc` and goes on: `docs/resume.md`.

The mathematics and the translation by PastaLean are in another repository, which imports these files; nothing here needs Mathlib.

## Writes in a list by an index, and `range` of a run

`KernelListSet.lean`: `xs[i] = v`, a statement of `execB` that evaluates `v`, `xs`, `i`, then does `setitem`: the index (`needIdx`), the length, what stood there, the write (`putItem`), the end of what stood there (`letEnd`).

| | |
|---|---|
| `does_setitem_list`, `told_setitem` | the place `k` that `spot` gives, from the start or from the end, has `v`; the others have what they had, and the length is the same |
| `out_setitem_list`, `told_far` | out of the list: a new `IndexError`, "list assignment index out of range", or the other message beyond 64 bits (`farText`); nothing was written |
| `Stock.put_same`, `Stock.put_other`, `Stock.put_at` | another name of the list sees the write; another list does not, also one that holds the same objects |
| `told_assign_at`, `told_assign_far` | the statement |
| `told_goes` | a whole call from what its body does: a value, or a new exception |
| `pair_call` | `def pair(xs, ys, v): xs[i] = v; return ys[j]` from `callFunc`: one list or two, any two constants that name places |
| `store_call` | `def store(xs, i, v): xs[i] = v; return xs` from `callFunc`, for any integer `i`: the list with the write, or `IndexError` and the memory as it was |
| `Model.writes` | the laws (`Any.Writes`) hold together with `Any.Ground`, `Any.Hosts` and `Any.Stands`, on the same machine and in the same worlds |
| `Model.old_write_refused` | the law without its word on what stood there is refused: then nothing at all is told of a list that has an item |

**The end of what stood there may run a program**, which may write in this very list: `LeanPythonTest/ListWrites.lean` has a `__del__` that appends, and the list is not what the write alone gives. So the laws ask, of what is
written over and of what goes in, that its end runs no code (`Facts.quiet`), as `setLoc` and `Grows` do. An index is an integer (`index_int`) or a bool (`index_bool`). For an object with `__index__`, `does_setitem_list` and `told_setitem`
hold if one knows what the call gives (their hypothesis `index`); no theorem gives that. Not here: slices, a subclass of `list`.

**Several writes in one statement, and a write that reads first** (`KernelMutate.lean`):

| | |
|---|---|
| `Targets`, `does_assign_many` | `t1, …, tn = e1, …, en`: all the values, then the targets from left to right, each in the memory that the one before leaves; the operands of a target are evaluated when its turn comes |
| `raised_assign_many` | a target that raises: those before it are written, those behind it are not |
| `does_aug_at`, `told_aug` | `o[ie] op= ex`: `o` and `ie` once, the item, `ex`, the write |
| `cross_call` | `xs[i], ys[j] = ys[j], xs[i]`, one list or two, any two integers that name places |
| `both_far` | `xs[i], ys[j] = v, v` where `j` names no place: a new `IndexError`, and the first write is there |
| `bump_call` | `xs[i] += v; return ys[i]` |
| `watch_call` | `a = ys[i]; xs[i] = v; return [a, ys[i], len(ys)]`: a read before the write, one after it, the length and a new list, on one memory |

They ask `Ground` and `Writes`, nothing else but `len` for the last one. `LeanPythonTest/ListMutate.lean` tries them for one list under two names and for two; a program that reads twice after the write and one that writes in a copy are told apart from `watch`, and only where the two names are one list.
**Outside**: a target with a star, a target over several lines (`.at_`), `xs[i] += v` where the item is not an integer.

`KernelRanged.lean`: `Ranges` was asked in each world. `told_ranges` gives it in all that are told, from `Ground` and three values that are read of the class (`Ranged`): the record, `__new__`, `__init__`; that the class is
under `rangeT` is proved where it is `rangeT` (`sub_range`). That these reads change nothing is proved from `Ground`. `ranges_iff`: `Ranges` said of any machine.
**`Model.joint`**: `Ground`, `Hosts`, `Writes`, `Ranged` and `Ranges` hold together on one machine and in the same worlds, for any facts that tell nothing of the class but the records of its two functions. The machine is that of `Model.ground` with one class more in what it reads (`selling`).
The former one has no `range`: every class that it knows is one written in Python, and `Ranges` asks for a record that says `builtin` (`Model.unsold`).
`Model.joint_world` has besides a module where the names and the functions are found, and a world to begin with where a list lives.
**`double_call`**: `for i in range(len(xs)): xs[i] = xs[i] * 2`, from `callFunc`, for any list of integers; it uses `Ground`, `Writes` and `Ranged` at once.

`KernelPop.lean`: `listPop` is the function that `Containers.lean` registers for `list.pop`: the term is taken out of the compiled module, no copy is made. `does_pop`, `out_pop_empty`, `out_pop_far`, and `told_pop`, `told_unpopped` in the worlds
that are told: the very item, one item less, "pop from empty list" and "pop index out of range". `Model.shortens`: the laws (`Any.Cuts`) hold with the others.
For an item that is not the last, what `arrErase` does, which is C, is asked (`mid_`).

`KernelMethod.lean`, **the way from `xs.m(…)` to the function**: `list_method` follows `evalB`, `callNat` (the method is found in the class, by `Ground`'s law of `mroStr`), the arguments, `callV` (the record), `bindSig` and `holding`, for a method in C of `list` of which all
parameters are by position, but for `append`, which has its own way. `methodFn` is what `regS` registers (`registers`, by definition). `last_call`, `take_call`: `def last(xs): return xs.pop()` and `def take(xs, i): return xs.pop(i)`, from `callFunc`: the very item and
the shorter list, or a new `IndexError` and the memory as it was, for any `i` of 64 bits and for a bool. Besides `Ground` and `Cuts` they ask what is read where the run starts (`Facts.ListMethod`); `Signed` and `Holds`, which the statements name too, are proved (`signed_pop`, `holds_all`). `Model.holds`, `Model.list_method_facts`.
What `restArr` and `padArr` give, which are C, stands in their types, as for `consArr` (`restArr_eq`, `padArr_eq`): the kernel needs no hypothesis any more, but **that the C gives this is trusted, not proved**, and tried on arrays that somebody else holds and on others.
Not proved: `pop` with a wider integer (`OverflowError`), with `__index__`, with a wrong number of arguments; a method of another type than `list`.

`KernelSlice.lean`, **a part of a list and its copy**. `xs[a:b]` is a new list (`makes_part`, `makes_sliced`): its cell is none of those that live, it holds the very objects of `xs` from `a` to `b` (`part`, an `Array.extract` whose ends are brought back inside, `edge`), and all else is as it was.
An end is an integer of any size, or is not written. `part_call`, `dup_call`: `def part(xs, i, j): return xs[i:j]` and `def dup(xs): return xs[:]`, from `callFunc`, with `Ground` alone. `twin_call`: `def twin(xs): return xs.copy()`, the same list by the function that is registered (`listCopy`), with what `last_call` asks besides
(`Cuts` for the read `Cell.get`, `Holds`, `Facts.ListMethod`, `Signed`). `returns_call` is for any `return e` where `e` makes something.
Not proved: a slice of more than 2^18 items (`Roomed`: the VM asks for room then, and may raise `MemoryError`; `xs.copy()` has no such bound, since it does not ask), a step, an end that is a bool or has `__index__`, a slice of another type than `list`, a slice that is written (`xs[:] = ys`).

`KernelRemove.lean`, **`xs.remove(x)`**. `list.remove` is now a function with a name and an equation (`removeFrom`, `Containers.lean`), which asks `keyEqFast` before `eqv`: `eqv` is `partial`, and the kernel knows nothing of it. `does_removeFrom`, `out_removeFrom`: whatever `==` is, as long as each
comparison gives its answer and leaves what is told, the first item for which it says yes leaves the list, or a new `ValueError` is raised and nothing is written. `told_list_remove`, `told_list_unremoved`: where `keyEqFast` answers (`Told2`: texts, integers, `bytes`, floats but for two NaN, `None` twice, a text and an
integer), nothing is asked of `==`, and the place is a calculation (`firstOf`). `drop_call`: `def drop(xs, x): xs.remove(x); return xs`, from `callFunc`. It asks what `last_call` asks.
Not proved: which answer `==` gives for other items (a bool and an integer, `None` and an integer, two lists, an instance): `does_removeFrom` takes it as a hypothesis. The test says what CPython does there, also where `==` changes the list.

`KernelChain.lean`, **`a < b < c`**, a chain of any length, with any operands: `Chain` says what each operand and each comparison does, from left to right; behind the first comparison that says `False`, and behind an exception, nothing runs and nothing is asked. `goes_chain` (as a value), `goes_chain_cond` (under `if`, `while`, `not`,
`and`), `raised_chain` (the first operand raises). `between_call`: `return a < b < c` for integers and bools and any two of the six comparisons. `rising_call`: `return xs.pop() < xs.pop() < xs.pop()` for any list of integers, from `callFunc`: the third one leaves the list only if the first comparison says yes; the answer, or an
`IndexError`, and what is left of the list (`rising`). It asks what `last_call` asks; the interpreter is as it was. Not proved: a comparison whose answer is no bool (then the value of the chain is that answer), and one that `compareOp` gives to `richcmp`.

`KernelBind.lean`, **`x.m(…)` for an instance, where `m` is a function in Python that its class has** and the instance has nothing by that name. `method_comes`: it comes to `callFunc g` with the instance before the other arguments. There are two ways to it, and which one runs is not known: `methStr`, in C, gives the function, **or gives up**
where it meets a key that is no text and has the hash of the name, in the dict of the instance or of a class of its MRO, and where `__dict__` was replaced. Then `callOther` runs: `fetch` binds the function (`told_bound`, a theorem from `Ground`), the instance is let go of, the arguments are evaluated, `callV` takes the function out again.
`method_from`: the same from one world, for arguments whose values nobody can name before it, and for one that raises: the call ends by that exception, and the function does not run. `goes_calls_method`, `makes_calls_method`: `method_comes` by what the function does (a value or an exception; a function that makes objects). The function is found before the arguments run: what these write in the instance changes nothing for this call. `use_call`: `def use(x): return x.m()` with `def m(self): return 1`, from `callFunc`.
Besides `Ground` they ask `Binds`: what `methStr` gives, and that `letGo` of a value that is told leaves what is told. The class is `Simple` (no `__getattribute__`, `__getattr__`, `__setattr__`; a `__dict__`) and `tame` (the end of an instance runs no code). `Model.binds_hold`, `Model.use_world`: the laws hold with those of `Ground`, and there is a module with a world to begin with.
It is to be used in place of `ends_method` (`KernelAttr.lean`), whose hypothesis `found` says that `methStr` always gives the function: that is false of an instance with such a key. Not proved: arguments by name, a method that is no function in Python, an instance with an attribute `m`, a property, a slot; the test says what CPython does with some of them.

**A function given as an argument** (`apply_call`: `def apply(xs, i, f): xs[i] = f(xs[i]); return xs`; `apply_twice` with a function whose body is followed too). `f` may change the memory, `xs` too: the place that is written is that of `i` in the list as `f` leaves it.
The function has to be one that something else keeps (`Facts.kept`, below).

## The calls, from the laws of the runtime

`KernelRuntime.lean`. `Enters`, `Opened`, `Gated`, `Inits`, `Summed` said which frames open and what is true in them, call by call. They are theorems now, for functions of positional parameters. What
stops a proof without any hypothesis is in C: `usualPrim` (may this call go the short way?), `openPrim`, `dropFramePrim` and the primitives of the variables. So their laws are said once, in
`Any.Runtime`, of no frame, no name and no program: `A L` are the worlds of which `L` (`Life`) tells the lists, the dicts, the variables of the frames, the depth and the arguments of the exceptions. `Facts` is what the program has made
before and leaves as it is, `Module` what this holds for the reference program; `Callee`, of which `Module` is one, what a call of `mixed` asks of it, without `run`.

| | |
|---|---|
| `held_enters` | any call of a function of positional parameters: a frame that is none of those that live, whose variables are the arguments; after it the caller has its frames and its depth again |
| `held_inits`, `held_summed`, `held_gated`, `held_opened` | the frames of `Gate.__init__`, `weighted`, the getter and `mixed`, with the bundles that stand in them |
| `makes_call` | what the body gives, the call gives, for a body that makes new cells |
| `callback_spares` | a frame calls a value that is a function in Python, of positional parameters (`Usual`), whose body the laws follow to its end by a value: behind the call the variables of the frame, and of all frames that are told, are what they were. A theorem, not a law. **It is not true of every call**, even where nothing traces: `PyFrame_LocalsToFast` writes in the frame of the caller, in CPython as here (`tests/conformance/callback_frame.py`). So of a callback that is not known it stays a hypothesis. Not said either: a callback that raises, one with captured variables, a generator, a call that leaves out arguments |
| `held_throws`, `held_quits` | `raise` in a frame of the module, and the end of a frame by an exception: its class and its arguments are told all along |
| `mixed_told` | **the call of `mixed` from any frame**: the value, or `Thrown`: there is an exception, new (none of its cells is one of those that lived), of the class `ValueError`, with the arguments that it was given, and the call ends by it; the earlier ones are as they were |
| `run_call` | **`run(shared, fail)` from `callFunc` to its value**, the four cases: asked are `Runtime`, `Module`, room for three calls, `runCost` objects before the next alert (at most 9; what is left is told), and for `fail` that `raise` makes a new exception (`Any.Raising`) |
| `told_rows`, `told_twice`, `left_right_call` | the same for lists that hold lists: `f(rows)` whose body is that of `left_right`, called |
| `Model.runtime` | a machine where all the laws of `Runtime` hold at once, whatever `Facts` says: so all the bundles that follow from them hold together too, there |
| `Model.raising`, `Model.old_refused` | this machine makes another exception at each `raise`, as `Any.Raising` says; and **there the law with one exception for all worlds is false**, wherever something is told of a world |
| `raising_of`, `run_call_error` | `ValueError("…")` through `callAny`, `instantiate` and `newObj`; and `run_call` where the exception is made by such a call: nothing is asked of `raise` |
| `Model.old_wait_refused`, `Model.old_locals_refused`, `Model.old_end_refused` | three other pairs of laws that were asked before and that no world has: below |
| `never_quiet`, `Model.old_quiet_refused` | the laws that were asked before, no alert in any world told of and `tick` that leaves what is told, are **of no world at all** where the 1024th object is due |
| `Model.run_model` | a module as `Module` says, on this machine, and a world to begin with |
| `Model.old_own_refused` | **the law of the first look of `o.n` as it was, of any class, is refused**: with `__slots__ = ("s", "__dict__")` and `o.s = 7`, `vars(o)` is `{}`, and the first look finds 7. The law asks that the class has no descriptor of a slot by the name (`NoSlot`) |

Both models ask for cells enough (`names`, all different): the logic does not know that `U` has two elements.

`fail = true` rests on `Any.Raising`: `raise ValueError(…)` makes an exception that is new against the cells told of, and which one it is, each world says. Before, `Throws`, `Raising`, `Gated`, `Opened`
and `Runner` named **one** exception for all the worlds of a predicate that stays true after `raise`: no interpreter that makes a new object each time can do that (`Model.old_refused`). The laws on what is
done with an exception (`unwinds`, `through`, `linked`, `handles`, `drops`) speak of those only that are told (`Life.Met`): its class, its attributes, its arguments.

`Any.Raising` is a theorem now for a class that only keeps its arguments (`Facts.Keeps`): `instantiate` calls neither its `__new__` nor its `__init__`, it makes the two cells itself.

`Any.Runtime` has two parts. `Any.Core` is assumed. The rest are theorems for the interpreter (`KernelGround.lean`, `runtime_of`), from `Any.Ground`: one law for each read or write that `caughtAt`,
`setContext`, `enterHandler`, `endFrame` and the others are made of, whatever context or traceback the exception has already. What stops there is `setContext.cut`, a loop that is `partial`. The search in `looseFrame`, `partial`
too, gives a number and touches nothing: whatever it finds, the rest is proved.
`Model.ground`: the laws of `Any.Ground` hold together too, on the same machine. **On that machine, not in `World`**: its memories (`Model.Store`) keep functions of the world, and nothing says that `World` has room for them. That was the blind spot of the first models of the import, whose laws were false together; for the other bundles what speaks is a reading, law by law, written in `LeanPythonTest/Cantor.lean`.

`Stands` is asked beside them by a program in Lean that stands for a function of Python, and looks first whether each name still gives what it gave: that a function, its code object and a built-in
function are themselves for `is`, and that a function has the code that `Facts` says. Of two objects it says nothing. `Model.stands`: it holds together with `Any.Ground`, on the same machine and in the same worlds.

From `Ground` too, about the worlds of `Any.Told`: `told_make` and `told_throw`, an exception that the interpreter raises itself is a new one with its arguments (`Thrown`); `told_misses`, so is the `KeyError` of
`d[k]` for a key that is not there, and the dict is as before; `told_args`, what `e.args` gives; `told_ends` and `told_dicts`, a dict that is told may let go of any value that is told, a list for example, where
`Any.raw_dicts` lets go of numbers and texts only.

**The attributes of an instance that is told** (`s.isDict r`), of a class that is told and is `Simple`, by the names that the class has not (`ClassFacts.free`): `told_adds`, `Fields` and `Adds` hold of it, with any told value as the one that is
written over. Then `told_read`, `o.n`; `told_write` and `told_assign`, `o.n = v`, where a name that is there keeps its place and a new one goes last; `told_delete`, `del o.n`; `told_undeleted` and `told_lost`, the `AttributeError` of `del o.n` and of
`o.n` for a name that is not there, with its text (`ClassFacts.name`), and the instance is as it was. Two names for one object are the same cell `r`; of another cell `under_other` says that it holds what it held. The end of the value that is written
over is told to run no code; when it comes, among other ends, is tested and not proved. What catches an `AttributeError` is not said: `Facts.mild` has no such class.

**`told_hosting`** (`KernelHost.lean`): a program in Lean may run in the frame of a function written in Python (`hosting`). The frame is opened with the arguments as a call opens it, its block only calls the program, and it ends as the
frame of a call does: the same code lets the variables go, and an exception has the frame in its traceback. If the program ends by a value, or raises a new exception, in the worlds where that frame is told, so does the whole
in those of the caller. The program leaves the cell where it waited when it
begins (`takeBody`): what it holds of the arguments is not kept until the variables have ended. That this gives CPython's order of finalizers is tested, not proved. It rests on `Any.Hosts` besides `Ground`; `Model.hosts`: they hold together, where a program that is none of `X.hosts` gives the alert when it is let go of (`Model.loud_program`): so `wait_` of any program, as a theorem that supposes `∀ b, X.hosts b` would have it, is refused (`Model.old_wait_program_refused`). Not said: anything of a function that captures variables, of a generator, of values whose end runs code.

What is told of an exception is its class, its arguments and its attributes, which are a dict that is told; not its context nor its traceback.

`fail = false` asks nothing of it. The laws are not proved of the interpreter, but for those that are equations; `LeanPythonTest/Runtime.lean` tries some.

## Laws that hold one after the other

A law of `Any.Core` or `Any.Ground` is asked of **every** world of `A L`: also of those that the other laws lead to. Each was true of one step, and some were false of two: `tick` was the first ("The budget"). On 29 December 2026 the laws were run on the real operations, and read once more with one question: which operation, done before, or twice, makes this false? What was wrong, and what is asked now:

| laws, one after the other | what the interpreter does | now |
|---|---|---|
| an exception waits (`waits`), then `refusal` says that nothing does | `.pending` | `Carries`: the worlds that are told are those where nothing waits. The write in `pendErr` alone leaves them; the write, then the reading that takes the exception, lead back. What is told of a run that raises is told once the exception is taken. `Model.old_wait_refused` |
| any value goes in a variable (`put`), then is read | a `.cell` reads as what it holds | `Facts.quiet`, which no cell is. `Model.old_locals_refused` |
| any value goes in a variable, a list, a dict, the arguments of a call or of an exception; then it ends (`dropped`, `write`, `let_go`) | a finalizer runs, the alert is given | `Facts.quiet` for whatever goes in; and the end of a frame is said of one that is told: it is forgotten **after** it has ended (`Past`, `held_again`). `Model.old_end_refused` |
| any exception, any value is handled (`handling`, `leave`), then another one | the end of the first may run code | which one is handled is told (`handled`); what is put back is `None` or an exception that is told (`Saved`); an exception ends (`let_go`, `handles`, `drops`) only if it is told (`Met`). `leave` puts back what `enter` gave, where the same was handled (`Under`) |
| any write in the cell of an exception (`exc_write`), then another one | the same, of the traceback or the context that stood there | the two writes that there are (`exc_traced`, `exc_linked`), of an exception that is told, with values whose end is told to run no code (`Life.Ends`, `safe`) |
| the frame of any call is left, set back, dropped | the last reference to a frame that nobody spoke of | only frames that are told |
| `cut` from any exception, with the second walker anywhere | it never ends, where the walker is not on the way | from what is handled, the walker there too, as `setContext` calls it |
| a generator gets a guard, then none (`gen`, `guard`) | the end of the guard gives the alert | these laws are gone. `settled`: the frames that are told are no generator's, nor called by one that runs, so `keptFrame` gives them back (`kept_same`) |
| what a dict holds is told (`right`), then an exception is forgotten (`unsaid`) that another dict held | the dict holds what nobody tells | `unsaid` asks that the dicts hold what stays told; `Thrown` says that there was a world before the exception |
| an exception is what the generators around handle (`outer`, any value), then `enter` and `leave` | `is` compares the attributes alone: another exception with the same ones is taken for it, and `leave` puts back the wrong one | `outer` is `None`. That `is` says yes of `None` alone is no hypothesis any more: `is_none`, proved. And **`None is None`** says yes in every world (`is_none_iff`, `is_const`; `...`, `NotImplemented`, `True` and `False` too), proved of the code of `is`: it compares the constants itself, and nothing is asked of what C answers |
| an integer that has the hash of a name goes in the dict of an instance (`o.__dict__[i] = 1`; `Keyed` lets it), then C looks for the name (`find`, `put`, `none_`, `lost`, `spot`, `puts`) | it gives up: `.dummy`, `Dict.unsure`; the search is made again in Lean, and is right | the laws let it give up, and the theorems follow the search in Lean (`does_askAt`, `does_askStr`, `does_putRare`). Nothing more is asked of a program. `Model.odd_told`: such dicts are among the worlds of the machine; `Model.old_lost_refused` |

**`Quiet`, the values that may go in**: `None`, booleans, numbers, texts; lists and dicts that are told; tuples of quiet values; an instance of a class of `Facts.tame` whose attributes are a dict that is told; a function in Python that something else keeps for the whole run (`Facts.kept`). A dict that is told holds quiet values,
and its keys are texts and numbers (`Good`, `good_tables`). **Programs that this leaves out**: those that put anything else in a variable, a list or a dict: an instance of a class with `__del__` or of one of which nothing is told, a function that nothing else keeps, a class,
a bound method, a file, a generator, a set, a variable that a function captures, an exception (`except … as exc`); and calls made by a generator that runs (nothing is said of `yield f()`), or that was resumed where an exception is handled. The values of the module are read (`glob`, `built`), not put anywhere.

**Why `kept`.** When a variable lets go of a function, C takes one from the count of its cell. If a name of the module (that the run does not write), an attribute of a class or the caller holds it too, nothing else happens: no other code runs, whatever the function holds. If the variable
was the last to hold it, the function ends, and with it its defaults, what it captures and its attributes, whose `__del__` may write in any list; the callbacks of its weak references are called. `Facts.funcs` does not exclude this: it says what the cell holds, not who holds the cell. So
the case is asked of `kept`, which says it of no function unless the user of the theorem does. The smallest program for which it is false (`tests/conformance/function_argument.py`, and `ListWrites.lean`): `def forget(f): f = None; return seen[:]`, called with `lambda v, x=Loud(seen): v`,
gives a list that the `__del__` of `Loud` has written in; the same function with a name in the module gives `[]`. `Model.lone_function_refused`: with any function in `Quiet`, no world of the machine has a frame told. **Not said**: a function made in the run, whose end would run no code
because it holds only quiet values (`lambda v: v * 2` written in the call): it would need its cell, its defaults and its captured variables to be told, as those of a list are.

The machine of `Model` has the same parts now, so that it would have refused the old laws: an exception that waits, which `refusal` reads; variables that are cells; instances whose end gives the alert, and what holds one, however deep, and functions that nothing else keeps (`Loud`);
the exception that is handled; the counter. `Model.Calm.quiet`: the end of a quiet value runs no code there. Its exceptions have no traceback and no context: of these two it refuses nothing.

Read and left as they are, assumed of the runs that `A` speaks of: `attention` is written by nobody else (a signal, a thread, `alert`, the C API, the collector's `refsWait`); the globals, the built-in names, the records of the classes and of the properties are not written over
while the program runs (`glob`, `built`, `record`, `prop`, `classes`), nor the hooks, `setrecursionlimit`, the tracing; `deepen` to any depth, though `stackLow` looks at the stack of the processor; the first look in a table is of C (`find`, `odd`).
`list_new`, `dict_new`, `exc_new`, `hosted` name what was made, not its address. `aside` makes a cell of any content, and says nothing of its end.

## Which laws serve today

30 December 2026. "Used" means: a proof about a whole program, kept outside this repository, names the theorem or one that rests on it; counted by names in the text of these proofs, not by building them. A law without a user is proved and tried here all the same, by its page of `LeanPythonTest`; it brings nothing yet.

| Operations | Files | Used by a proof about a program | No user yet |
|---|---|---|---|
| variables, constants, `return`, statements in order, calls by position | `Kernel`, `KernelCalls`, `KernelRuntime` | yes | |
| integers: `+ - *`, comparisons, `if`, `and`, `or`, `not` | `KernelInt` | yes | a bool compared with an integer |
| `//`, `%` | `KernelDivide` | | all |
| `for` over a `range`, over a list that does not change | `KernelLoop`, `KernelRanged` | yes, with `break` for a `range` | a list that its body changes, `break` and `return` in a loop over a list |
| `for` over a dict | `KernelIter`, `KernelWalkModel` | | all |
| `raise`, `try`, `except C`, `finally` | `KernelExc`, `KernelFinally` | yes | `except` without a class, or `as e` (`clause_all`, `clause_named`), a clause that is passed (`clause_miss`), `raise` alone (`raise_again`) |
| dicts: read, write, `del`, `in`, `len`, a missing key | `KernelDict`, `KernelGround` | yes | |
| attributes, methods, `__init__`, properties | `KernelAttr`, `KernelMixed`, `KernelInit`, `KernelHost`, `KernelResume` | yes | several calls from Lean (`around_…`), a refused one |
| texts: `==`, `in`, `+`, truth, `strip` | `KernelText`, `KernelStrip` | yes | `s += t` |
| a new list, lists in lists, `append` | `KernelNew`, `KernelRows` | yes | |
| `[e1, …]` whose items write or raise | `KernelDisplay` | | all |
| `xs[i] = v`, two targets, `xs[i] += v` | `KernelListSet`, `KernelMutate` | yes | a function given as an argument (`apply_call`); a second target that raises |
| `xs.pop()`, `xs.pop(i)` | `KernelPop`, `KernelMethod` | yes | |
| `xs[a:b]`, `xs[:]`, `xs.copy()` | `KernelSlice` | | all |
| `xs.remove(x)` | `KernelRemove` | | all |
| `a < b < c` | `KernelChain` | | all |
| `module.f(x)` | `KernelModule` | | all |
| `x.m(…)` for an instance, `m` a function of its class | `KernelBind` | | all |
| default values | `KernelDefaults` | | all |

The theorems whose name ends in `_call` (`last_call`, `drop_call`, `double_call`…) are examples: each follows one small function from `callFunc`, and shows that the laws compose. Nobody has to use them.

## Every hypothesis

One row for some fields of one bundle; `extends X`: the bundle that it goes on from; `=`: a definition, not a structure. `tests/hypotheses.py` reads this table and the sources: every field has one row.
**That a read of a cell changes nothing that is told is no law any more, since 31 December 2026.** `Cell.get` says in its type that it leaves the world as it was (`cellGet`, `VM/Value.lean`; `Cell.get_state`), as `padArr` says what its array
is, and `get_keeps` follows for every predicate. Nothing asks it: 24 fields of `Core`, `Any.Ground`, `Any.Hosts`, `Any.Stands`, `Any.LeavesOut` and of the bundles inside are theorems of the same names, from `Machine.Reads`, `Shop.Reads` and
`Base.Reads`, which are proved of the interpreter (`python_reads`, `shop_reads`, `base_reads`) and of the models. `LeanPythonTest/Reads.lean` fails if one comes back, there or under another name. The bundles for the
evaluator itself (`Still`, `Leaves`, `Locals`…) keep the fields, marked `proved` below: whoever makes one by hand writes `get_keeps _ _`.

What this rests on stands beside the C code of `cellGet`, one line, and was there before as a law: the type says it, the line does it, no proof ties them. The world is what the cells hold and what waits; **the counts of references are not in
it**. A read counts one reference more, and what looks at a count (`cellAlonePrim`, `ownedRefs`, `elemRefs`) may answer otherwise after one: this was so before, for Lean takes and gives back references where no proof
sees it, so that a law on such a primitive must hold whatever the counts are. `Cell.read` says nothing of the kind: it writes the cell where a list is lent to code in C.

**Not every cell is a `Cell`.** The compiler lets go of an object between two statements, where no proof sees a step, and the end of an object writes: `deadKeys`, `attention`… With an ordinary cell for `deadKeys`, two reads with such an end between them
were proved equal, and gave 0 and 1 (from `0240d9b4` back to `643f22ca`; no theorem read such a cell). Nine cells are written there, or by the allocator or a signal: they are `Late` now, whose read promises nothing. `LeanPythonTest/Reads.lean` finds them: it takes the functions
that the C code is given for the end of an object, follows all that they call, and fails if one writes a `Cell`, or runs a function that a cell holds. The program that gives 0 and 1 is there. What the handler of a signal writes (`attention`) is not found so: it is C (`sigOp`). The same holds
for any primitive whose type would say that the world is as it was: true of its line of C is not enough, nobody may write between two statements what it reads.

Three ways round that search, each looked at since:

* **A cell that is not a global one** (what a variable holds, the field of an object). The end of an object writes none: the one place found is `mkU`, which gives the handle of a cell that it has just made. `LeanPythonTest/Reads.lean` fails on a second one.
* **The C itself.** Twelve pieces of C run there, named in the same test, which fails on a new one or on one that calls a function it was given. None calls an extension: the `tp_dealloc` of an object of C waits for a statement (`noteDead` only notes it),
  and so do the lists lent to an extension: what C changed in its own copy comes back by `lookIn` (`Cell.read`, `take`, the return from C, the release of a block), all of them steps that promise nothing. One piece writes a cell, `attnSwap`, for `attention`, a `Late`. That each of the twelve does no more was read by a person, not proved.
* **The other threads.** A thread writes a cell only while it has the turn (the GIL), and the turn is given in the places that `tests/turns.py` names, no other: each is an action that the logic knows nothing of, so no proof goes from one side of it to the
  other. Two exceptions: `attention`, which a thread writes to ask for the turn; and `anyhow` (`Capi/State.lean`): C code that makes a thread state goes on without the turn after one second, and may write `stateCount` and `states'`, ordinary cells of which no
  law speaks. The nine pieces of C whose types say that the world stays are in the test too, each with a number made from its text: whoever changes one has to read it again, and to write the new number.

**The handle of a `Late` is private.** It was not: `(deadKeys.ref.ref _).get` made a `Cell` of a `Late`, two reads of it were proved equal, and gave 0 and 1. No source did so, and none does by accident now: `Late.casesOn` and `privately`, which would still give the handle, are refused by
`LeanPythonTest/Reads.lean` outside `Value.lean`. One way is left that no check sees: `revive`, which takes an address and gives the cell there; given the address of a `Late` it would give its handle.

### What a function without an action promises

An `opaque` function that is no action answers the same for the same arguments: the logic takes it so, with no axiom and no law. When its code is in C, or replaced, nobody proves it. All 168 of them were read, and `LeanPythonTest/PureC.lean` holds the closed list, each with the hash of its code: a new one, or a
changed one, fails there until it is read. It looks at what the interpreter is made of, `Interpreter/` included, but not at the two entry points (`Main.lean`, `LibPython.lean`), nor at `PythonLib/Start.lean`: their C is actions alone, by reading. The functions fall in three:

* **107 give what their arguments say** and nothing else (`ByteArray`, texts, numbers, arrays). Some write in place, in an object that nobody else has.
* **37 give an address or a text that stays as long as the process** (`None` for C, the table of a type).
* **24 do something else**, and each line says what, and why nothing false comes of it: memory for GMP; addresses of a text while it is hashed; searches that C alone calls; `sortPrim` and `decWidePrim`, which give up when memory is short, and whose callers do the same work the general way; `setAtPrim`, which says whether it wrote in
place, and is heard by `setAt` alone; that `setAt` gives the same either way is a law (`KernelDict`). That is reading, not proof.

**Sixteen were in no list, for the logic could say something false of them; they are actions now.** Could a published theorem draw a false equality from one? Every theorem of `VM/` was searched for them, statement and proof:

| Functions | What the program did; what the logic said, by `rfl` or from `a = b` | Theorems that used one |
|---|---|---|
| `elemRefs`, `valueRefs`, `contentRefs` | count references: 2, then 4, for the same array; the logic: the same number in all worlds | none (`elemRefs` stands in the equation that Lean makes of `mkWeak`; nothing uses it) |
| `textGrowth` | looks whether a text is held once, and at its room; the logic: the same | **one, `does_textRoom`**, and through it those of `+` and `+=` of texts. What they conclude was true: a read changes nothing that is told. But they did not say that they suppose it; now they do (`Roomy.grows`) |
| `bytesGrowth`, `dictGrowth`, `arrayGrowth`, `isFull` | the same for bytes, dicts and arrays; the logic: the same | none |
| `Guard.key`, `Guard.block` | read what a guard holds, which `disarm` takes away: a key, then 0; the logic: the same key for ever | none for `key`. `block` stands in the bodies of `truthy` and `iterOpt`, thus in their equations and in the theorems on `if`, `in` and `for`; these take the branches of numbers, texts, lists and dicts, where it is not called |
| `refData` | reads an object of C at an address; the logic: the same for ever | none |
| `ctorAddr`, `field0` (`VM/Capi/Core.lean`), `fieldPrim` (`tracemalloc`), `isAt`, `textMark` | the address of a value that is no handle: two for two equal integers; the logic: one address for equal values | none |

`Roomy.grows` is thus **one more hypothesis**, of the theorems on `x + y` and `x += y` for texts alone (`does_textRoom`, `does_add_text`, `does_value_add`, `does_aug_text`). Their statements name `Roomy`, so that their text is the same and they ask for more; who gives a `Roomy` gives two proofs, not one. `len`, the calls, the lists, the dicts, the
strips and the theorems on C do not use it.

An action costs what a function does not, in `M`: its answer goes through `Res`, and a `USize` is an object there, a new one at each call (`bytes(range(256))` made one for each byte, and took a tenth more instructions). So the four `…Growth` give a `Nat`, which is no object when it is small, and
`Guard.hasBlock` a yes or no.

**One function is left whose answer may change and is heard by theorems, `findStrU`**, the search of a name in a dict, where a key of a subclass of `str` has the hash of the name.
Such a key stops the search if its class has an `__eq__`, and then the answer is `unsure`; but a guess is tried first, the last place where some dict had this name, and it may find a plain text behind that key. So the same dict may answer `unsure`, then a place,
and a class that gets an `__eq__` later, or loses it, changes the answer too. `findStr` prefers the plain text (`findText`), so that it gives one place while the odd key has an `__eq__`. **It may still give two when the class has lost it**: then the odd key itself is found, or, by a guess, the plain text behind it
(a review ran the case: 0, then 1). A write by the interpreter may go to either, and after `del S.__eq__` a name so doubled may be read otherwise than CPython reads it (`docs/next-language.md`, 1.7); no other case is known. The callers of `findStrU` itself ask the general way when it is `unsure`. The theorems on dicts allow both answers (`Tables.find`: `unsure`, or the place) and speak of keys that are texts and integers, for which the place is the same.

**`padArr`, `restArr`, `consArr`** say what they give, not that the world stays: an array is a value, which nobody changes while another holds it, so no step between can make the equation false. An extension writes in its own copy of a list, never in the array.

**`excT name` is a class, for every name** (`excT_class`, no hypothesis): the table of the exceptions holds values with the proof that they are classes, as `listT` does. Which class it is, and what the laws ask of it (`mild`), no type says. The rules that take
`excT "IndexError" = .cls err` keep it, for it names `err`; whoever applies them has an `err` by the theorem.

**Laws that are theorems since 31 December 2026**, and what each rests on. Eleven primitives say more in their types than they did; the line of C stands beside each (`VM/Value.lean`, `VM/Code.lean`), and no proof ties them:

| Law, now a theorem | What the type of the primitive says | Why the C does it |
|---|---|---|
| `func_same`, `built_same`, `code_same` of `Stands` (`Value.is_handle`) | `sameCell`: true *if and only if* the two handles are one; `anyConst`: true only if one of the two is a constructor without fields | it compares two addresses. A handle is an address, never copied: one handle has one. This is said of handles alone: `.func r`, made twice, is two objects of Lean, and `sameObj` says no more than before. A constructor without fields is what `lean_is_scalar` finds |
| `order_keeps` of `Writes` (`orderly_state`) | `orderly` leaves the world | a read of one word of C. Its writer is a step like others; `LeanPythonTest/Reads.lean` looks that no end of an object is one |
| `keep_`, `waits` of `Holds` (`holds_all`) | `keepOn` leaves the world | there is no instruction |
| `got` of `Cuts` (`got_items`) | `cellRead`: `cellGet` after it gives the same | its last line reads the word that `cellGet` reads, behind its own write |
| `usual_keeps` of `Core`, `plain_keeps` of `LeavesOut` | `usualCall`, `plainCall` leave the world | they read what three cells hold, and nothing else |
| `kind_keeps` of `Core` (`clsKind_state`), `look` of `Ground` and of `Leaves`, `plain_keeps` of `Still` (`hasFrameObj_state`), `read_keeps` of `Locals` (`slotGet_state`), `sub_keeps` of `Ground` (`inMro_state`) | `clsKindPrim`, `frameObjPrim`, `slotReadPrim`, `inMroPrim` leave the world | each reads the words of one record, or of two cells one behind the other. `inMroPrim` compares addresses of handles, never of values |
| `same` of `Core` | nothing new: `Value.is_handle` | one list is itself |

And without any primitive: `Signed` (`parseSig` goes over a list of characters, which the kernel can do); `cls` of `ListMethod` can be had (`list_class`: the type of `mkClass` says that it gives a class); `sub` of `Ranged`, which stays a field, is proved where `c` is the class `range` (`sub_range`).
`hook` of `Classes`, `Keeping`, `Ranges`, `Ranged` is gone with what it spoke of: `callV` calls `callAny` itself, not what a cell holds.

`same_keeps` of `Core` stays a hypothesis: `x is y` asks first whether the two values stand at one place (`sameObj`), which no type may say anything of.

**When a type must not say "the world is as it was".** Then two such steps with nothing between them are proved equal, their answers too. So the answer must depend on the arguments and on the world, and on nothing else. Three that only read, and may not say it:
`stackLow` (the depth of the stack of the processor is no part of the world: a frame deeper, the same world, another answer); `samePtr` and `sameObj` of values (a value that is computed twice may stand at two places); `dictStr` (where a key that is no text has the hash of the name, the answer
may be the value or "ask", by the place where some name was last found).

**Laws that cannot be theorems as things are.** The world is opaque: no equation ties a write with a read, and a type that said "after this write, that read gives `a`" would need a witness, a world where the opaque `cellGet` gives `a`; there is none to show.
That stops `put_` of `Writes`, `last_` and `mid_` of `Cuts`, all of `Hosts` but what is a read, and `code_is` of `Stands`. Others say what was put somewhere when the interpreter started, or when the module was imported: `fn` of `Ranges`, `cls` `new_` `init_` `newR` `initR` of `Ranged`, `found` and `record` of
`ListMethod`. Others say what the end of a value leaves alone: `gone` of `Binds`, `let_go` of `Mods`. And the searches along the classes (`found_keeps` of `Binds`, `new_keeps`, `init_keeps`) may tell an extension that watches classes (`classSought`), whose code may write: that they leave what is told alone is said of runs without one.

**The write of a list, under one hypothesis on the memory** (`VM/KernelMemory.lean`). The witness that is missing above is asked for, once: `WorldMemory`, *for every cell, every array of values and every world there is a world where the array stands in that cell and all else is as it was*. It is asked only where nothing is owed to C on the cell, and of no more than 0x20000 values. It speaks of
no function, no length and no program, and it is believed, not proved. The rest is in types, each of a cell on which **nothing is owed to C** (none of the marks 1, 2, 128: `dueC`):

| Primitive | What its type says then | Why the C does it |
|---|---|---|
| `cellRead` | the world stays | C is called behind the mark 1 only |
| `cellTake` | what was there comes out; no debt and no other cell changes. Not what the cell holds until the write that follows: nothing | C is called behind the marks 1 and 128 only |
| `listSetPrim`, the C of `cellSet` for lists | *if* there is a world that is the one before but for these items in this cell, the world after is such a one | it writes one word. What is let go of runs no code: its end is noted in cells that are `Late` |

So `read_told` and `push_wrote`: `append` leaves the items with one more, and nothing else changed. An extension may have a reference to a list on which nothing is owed: the marks say what a read or a write has to do first, and only code of the C API sets them.
*What "every other cell" covers.* The types speak of every handle. Two sorts of cells are not as they say, and nobody can see it: a `Late`, which the end of an object may write, whose handle no program has and no theorem names outside `Value.lean` (`LeanPythonTest/Reads.lean` looks for it), and whose reads promise nothing (`lateGet`);
and a cell that has ended, whose memory serves again: who could read it would hold it, and it would not have ended.
A type that promised the write without its condition would be `WorldMemory` in disguise; asked of contents of every type it would be false (there are more functions from worlds than worlds). It would be false too if a constructor of `Value` held a function of the world; all go through a handle (`U`). `LeanPythonTest/Owed.lean` tries the C on cells with and without marks, `tests/mutants.py` makes it wrong, one way at a time.

*The other steps leave the lists alone.* Each primitive in C that the laws of `Core` and `Ground` reach says so in its type, in one of three ways (`VM/Value.lean`):

| Promise | What it says of the world after | Of what |
|---|---|---|
| `Still` | no debt and no content changes | what reads, counts or compares: `dictStrPrim`, `latePrim`, `attnPrimW`, `argArrPrim`, `stackPrimW`, `same…Prim`, `alonePrim`, `heldW`, `oneMoreW` |
| `Rest c` | the same, but for the content of `c` | `cellTake`, `cellSet`, `listSetPrim` where nothing is owed on `c`; a new cell (`newPrim`, `listNewPrim`) |
| `Lists P` | on no cell is anything owed on which nothing was; every list but those of `P` on which nothing is owed holds what it held | what may let go of a value, or look for a name: `letGoPrimW`, `putAtPrim`, `strAtPrimW`, `hasAtPrim`, `attrPrim`, `aloneFwdPrimW`, `slotSetPrim`, `slotIntPrimW`, `openPrim`, `dropFramePrim`, `enterPrim`, `leavePrim`, `setPosPrimW`, `tickPrim` |

`Still` does not say that the world is the same: two such steps would then give the same answer, which is false of a count. `Lists` says less than `Rest` because the end of a value, in the order of CPython (`lp_let_go`), writes in cells that its arguments do not name: a weak reference, the dict of a frame object. None is a list of a program.
**What may run a program has no such type.** `attrPrim` asked the `__eq__` of a key of a class that is no text; it now answers `dummy`, and `mroStr` asks. `LeanPythonTest/Reads.lean` has the whole list of these primitives, with the C that was read, and what that C may call. `LeanPythonTest/Owed.lean` tries each, `tests/mutants.py` makes each wrong. `stackPrimW` has no mutant of that kind: it is given no cell, so that it has no list to spoil; only its answer is tried.
What is let go of by a write may be the last reference to an object of an extension: its `tp_dealloc` does not run there, where it might write in a list, but at the next safe point (`refFree`, `Capi/Core.lean`; `tryForeign`, with an address that no call would survive).
Not said, and false in general: that a write leaves the flag `attention` alone. What is written over may be the last reference to an object with `__del__`.

*What is told of the lists, without a law* (`VM/KernelWithLists.lean`). `WithLists A` is `A`, and of each list that is told: nothing is owed on it, and the read of the interpreter gives these items. `WithLists.read`: `len` and the others read them. `WithLists.step`: a step whose type says `Lists P` leaves them. `WithLists.append` and `WithLists.new`, under `WorldMemory`:
a write and a new list give them. Supposed besides: that `A` does not depend on what the lists hold (`Blind`), which speaks of `A` and of no function. What a write must leave for `A`, the flag `attention` for one, is a parameter (`Same`) and is not proved.

*A whole call, without these laws* (`VM/KernelClient.lean`). `append_and_count_shelved`: `def f(xs, ys, x): xs.append(x); return len(ys)`, from `callFunc`, for two lists or one list given twice. `CallLaws` has the laws that its proof uses: none says by itself what a list holds or what `append` leaves, and `call_laws` proves each of them from `Ground`. `CallLaws.shelved`: they
hold with the lists told by the read (`Shelved`, which is `WithLists` and `Apart`), for each step leaves the lists by the type of its primitive. `shelves_told`: `holds`, `holds_keeps` and the write of `append` (`Shelves`) are then theorems.
Supposed besides, **none of it from `Ground`**, and visible in the statement:

* `WorldMemory`;
* `Follows`: `A` holds in the world that an `append` leads to, where the write is given: that the items are those with one more, that no other cell changed, and that the flag `attention` stands as it did. What `A` reads from cells is then a theorem (`wrote_get`); what it says by reads in C of which no type speaks (`Unmoved`, below) is supposed;
* **`Spares`: `append` of a told value, on a short list, does not raise `attention` itself**. Not proved; tried on the C (`LeanPythonTest/Owed.lean`, mutant `pushFlag`);
* **`Undisturbed`: nothing else raises it during that `append`**: no signal, no other thread, no callback, no finalizer. A hypothesis on the run;
* **`NewFrame`: the variables of the frame that is opened are no list that is told**, for the calls that the theorem speaks of. A law of a new cell, as `list_new`; it asks of `A` that the lists which are told live. Not proved; tried (mutant `shared`);
* where the call begins, nothing is owed on the lists that are told, and none of them is a cell that the call writes (`Apart`, which speaks of handles alone).

What the types of the primitives promise is believed of their C, as everywhere here. That nothing is owed on the cells of the interpreter is not asked: the laws of these cells (`deep`, `deepen`, `enter`…) are still laws, in `CallLaws`, asked of `A`.
The form of these premises has no contradiction in it: all of them are true at once of a small machine, with a world where the call may begin (`Model.given_together`, `VM/KernelClientModel.lean`), and of the interpreter the same words are the premises of the theorem (`given_real`). `Model.call_together` adds the program: for any two lists (the first shorter than 131,072), on that machine and in one world, a function with this very body, a `len` that its module does not hide, the limit and the lists, all that the theorem asks before its conclusion. In that machine nothing is freed and no cell is used again; it is no picture of `World`.
**Each of the three is needed, and none is another**: `Model.loud_refused`, `Model.signal_refused` and `Model.shared_refused` are machines where all the other premises are true, with what the types say, and one is false: `append` raises the flag, a signal comes during it, the first frame has its variables in the cell of a told list, which then does not read as it is told. **`Follows` has its own**, `Model.answer_refused`: after the `append` the machine answers that the stack is low. What is written is right, no other cell changed, the flag is as it was, all the other premises are true, and nothing that is told of a world is true of the world after. So `Follows` says more than "nothing else changes", and no type of a cell gives it.

*The same call, asked only of its own steps* (`VM/KernelClientRun.lean`). **`append_and_count_run` is the statement to use.** No predicate on worlds, no law: `steps` lists what the evaluator does for this call, in its order, and `Along` asks each answer of C once, in the world where it is read. Supposed: `WorldMemory`; that the lists are as told where the call begins, with nothing owed on them, and are none of `depth`, `curFrame`, `curPos`;
that the call is usual, that its frame has this code and has its variables in none of these lists; and the answers along `steps`. Given: the value, `len(ys)` after the `append`, and the lists. The world after the call is not spoken of otherwise, so that a second call has to be asked about again.
`run_asked`, `shelved_by_run`: all of it follows from what `append_and_count_shelved` supposes, so it asks no more.
Its premises are true together in a small machine, for any two lists or one given twice, the first of fewer than 0x20000 items, if there are cells without end (`VM/KernelClientRunModel.lean`, `Model.run_together`): said of any machine (`Any.Asked`), they are those of the theorem when the machine is the interpreter's primitives (`asked_real`). They are true too where the write of the position empties `ys`, so none of them says that it keeps its length; and false where `append` raises the flag or a signal comes during it (`Model.run_refused`). It is not shown of the interpreter itself. It is looked at in the interpreter that runs: `tryRun` (`LeanPythonTest/Owed.lean`) goes through these steps in 800 calls, and a flag that is raised before any one of the looks is seen there. Of the record of `len` it looks only that there is one.
What the flag says after the `append` is asked there as an answer: that `append` does not raise it (`Spares`) and that nothing else does (`Undisturbed`) are not told apart any more.

*The same, listed by a program* (`VM/KernelAsked.lean`). For a module of functions made of `return`, `xs.append(e)`, `if` on one comparison of two integers, `v = e` for a variable of the function, integers, `+`, `-`, `*`, `//` and `%` by an integer that is not 0, `-e`, the six comparisons of two integers as values, `len(xs)`, `xs[i]`, `[a, b]` and calls of the functions written before: `Fun.read` reads what the compiler gave (not trusted: `Fun.read_code` says that it is this very code), `Fun.run` is what a call means, and `Fun.asks` lists its steps and each answer that it reads. The list is a tree: what follows a call speaks of the frame that was made.
`CallStatement`: if these answers are given, `callFunc` gives what the function means, for every such module, function and call that has a meaning, with as many arguments as parameters, and with `WorldMemory`, the lists as told at the start, and `Ctx.Own`. **Proved in `VM/KernelAskedRun.lean` (`call_runs`)**, by an induction on the expression, one on the body and one on the module: none names a program. **That a variable holds what was written in it is supposed, at each read**: no type says it; the trial checks it. Where a variable is written, unless it is an integer in place, that its cell is none of the lists (`free`): the types of the two writes say that nothing else of a list may change. **A new list** is one more number, and `C.ρ` names its cell before it is made; that the cell which comes out is this one, none of those known and none where the interpreter writes at each call, is among the answers (`new`), and that it holds its items is proved, from the type of `listNew`, which is believed of its C, and `WorldMemory`. So nothing is said of a call where a list that is no more gives its cell to a new one. That the cell of a frame is none of the lists is asked again where the frame ends, since there may be more lists by then; and `Told` asks for a cell on which nothing is owed, which says something only where no list is told. An argument of a call inside may be a length or an item that the meaning computed: what is supposed is that the new frame holds the arguments that it was given; that the evaluator computes these very ones is proved. `VM/KernelAskedModel.lean` (`call_together`): in the small machine, every answer on the list, the memory and the lists at the start are true at once, for every such module (`Whole`: names and cells of their own, none called `len`) and every call with a meaning, as long as the recursion limit leaves room, for cells without end and all different (`Cells`), and for a call that names only lists that are there (`Lists.Within`: of a call that names a list which it is itself to make, the answers are never true; a list that is merely not told is left out too, and the theorem does not ask it). This machine does not count arguments and its frames have room for any variable, so that includes calls which the interpreter refuses; a name leads to the same value from every dict; and ten of the answers (`usual`, `untraced`, `closed`, `stack`, `plain`, `clean`, `noArgs`, `counts`, `free`, `freeInt`) are constants there, and an integer is never written in place, so it is no evidence about them. Nor about `new` and `fresh`: that a new cell is the one named and none of the others is how this machine makes cells, or is `Cells`; and a step of this machine raises no flag. Of the interpreter nothing of that is shown: no proof gives any of these answers, nor the world at the start. **A proof may be right and speak of no real call**: the hash of a name is another one in each process, a position changes with an empty line, and a theorem that writes one of them as a number has premises that are false of nearly every call. Neither the proof nor the model sees that. So a statement about one program says `f.bare = …`, without positions nor hashes (`Fun.bare_run`: equal ones mean the same), and a trial in the interpreter, on the very text of the program, is part of what has to be given with it. No loop, no exception, no `not`, `and`, `or` or chain, nothing after a `return`, no condition that is a value (`if x:`), no `pass`, no `[*a]`, no `v += e` nor `a = b = e`, no `pop`, no write by an index: the reader refuses them. An operand that is a boolean is read, and the call then has no meaning here.
`LeanPythonTest/Asked.lean` goes through this very list in the interpreter: 99 answers for a call of its first program, 27 of them the flag, which is raised before each in turn and seen there. It does not show that the list is complete (the theorem does), nor compare positions, nor say whether an integer was written in place; and no frame and no list ends in it: the trial still holds them, so a cell that is given again is never seen there. A list that the call makes and that cannot be reached at the end makes the trial fail: such a call, which the theorem covers, has no trial. The call itself is made beside it.

*Which `A`?* (`VM/KernelClientSeen.lean`.) The largest one is told by the primitives themselves: **`Any.Always L w`: from `w`, whatever steps of such a call are taken, in any order and number, the primitives answer as they should** (`Any.Seen`: seventeen answers; `Any.Moves`: fifteen steps). It obeys `CallLaws` and `NewFrame`, and `Follows` too (`always_laws`, `always_frame`, `always_given`), and whatever obeys them holds
only where it does (`always_most`, `always_iff`). `Any.Peace` is `Undisturbed` from there on, and `Any.Smooth` the two together: all that the theorem supposes of its predicate but `Spares` is a theorem of `Smooth` (`smooth_given`, `smooth_most`). So `append_and_count_always` has no predicate to choose. **This moves these hypotheses, it does not take them away**: what they supposed of each step is supposed once, of the world where the call begins.
The number of steps has no bound: a signal that would come long after the call makes `Smooth` false too. So it is of `CallLaws` and of `Ground`, whose laws hold after any number of steps. And more is asked that the call has no use for: that a frame reads as before once it is dropped, and the answers for any value and any cell. `Spares` is not among the laws that it is the largest for (`Model.spares_lost`).
**None of the seventeen answers speaks of what a list holds** (`Seen.any_lists`, `Seen.any_memory`): the flag, tracing, an object for a frame, the empty array of the arguments, the stack, is a call usual, the frame that is made and its cell, the depth, its limit, does a frame end `.clean`, a variable (of `ys`: the handle), a name in the globals and in the builtins, the record of a function, `listOpen`, the flag once more.
And the premises do not hide it: `Model.stray_allowed` is a machine where all of them are true and the write of the position empties `ys`. What is false there is what the type of that write says. So that `ys` keeps its items comes from the types of the primitives.
That it holds of some world of the interpreter is **not shown**, and cannot be by proof alone: no theorem says what a cell of the interpreter holds when a program starts. What is there and what is missing, answer by step (17 × 15 = 255):

| Steps | What types or theorems say of the seventeen answers after them | Missing |
|---|---|---|
| a frame is forgotten | the world is the same: all | 0 |
| the flag read in two ways, the array of the arguments, the stack, a name searched in two dicts (`Still`) | the five that `Cell.get` reads: `tracing`, `listOpen`, `depth`, `recLimit`, the record of a function (`Cells.steps`) | 6 × 12 |
| `append` | the same five (`Cells.push`), and the two of the flag by `Spares` and `Undisturbed` | 10 |
| the position, the depth, a frame made, entered, left, dropped, the end of `None` (`Lists`) | none: their types speak of lists only | 7 × 17 |

So 201 of 255. Two kinds of types would give 89 of them, without a change of any C: *what an answer is read from* (`hasFrameObj`, `slotGetPrim`, `usualCall`, `dictStr` read cells: to say which, and what of their content; `argArr` gives `#[]`), and *that a step writes in its own cell alone*, for the position, the depth, the frame that runs. Each would be believed of its C, with a trial and a mutant. The other 112 would stay suppositions: what follows a frame that is made or dropped and the end of a value, which may write elsewhere (a weak reference), and after the other steps the stack (the world has no word for it),
the flag (raised from outside), that a frame ends `.clean`, and the frame that is made. And so would the world where it starts, which a running interpreter can look at.
*After one `append`*, what `Follows` adds to what is proved is `Unmoved`: eight answers that C gives, the same before and after (`seen_after`). Tried on the C (`tryAfter`, `LeanPythonTest/Owed.lean`), with a write that the comparison has to see; no mutant.

The laws `grows` and `holds` of `Core` still stand as hypotheses for the other programs: to get them for `WithLists A`, each other law has to be shown for it by `WithLists.step`. Those that write in a dict, or in a cell of the interpreter, will need that nothing is owed there either.

**What the laws say of memory.** A new cell is none of those that live (`list_new`, `dict_new`, `exc_new`; for the import, `new_` of `Any.Loads`), in every world that is told, and that world is followed by one that is told (`list_`, `dict_`, `exc_`). So there is no last cell: `endless`. The model machines
have cells without end for that reason: a machine with a finite memory obeys these bundles only with an `A` that tells none of its worlds, and then they say nothing of it. What the laws say of the interpreter is thus said of runs that find the memory they ask for: in the program, `mkCell` ends the process where there is none, and gives no answer. To say more, the laws would have to
count the cells that are left, as `left` counts the objects before the next alert: `list_`, `dict_` and `exc_` would ask for room, and with them every theorem that makes an object. That is not done.

The kinds:

* `C`: a law of C code, or of a cell: the kernel has no equation for it;
* `start`: a fact on the world, or on the program, at the start. That it stays so is said in the same field: the bundle is asked of all the worlds that the predicate allows;
* `missing`: about code of Lean that has an equation, or could have one: a theorem that is not there;
* `domain`: a choice of what the theorems speak of;
* `part`: another bundle, with its own rows; `proved`: no hypothesis any more, or never one.

From `Runtime` are proved, so that no program has to ask for them: `Enters`, `Calls`, `Still`, `Locals`, `Grows`, `Named`, `Length`, `Dicts`, `Adds`, `Fields`, `Making`, `Inits`, `Inside`, `Throws` (with
`Any.Raising`), `Gated`, `Summed`, `Reader`, `Property`, `Mixes`, `Opened`, `Handles`, `Unwinds`, `Through`, `Hands`, `News`, `Shows`, `Classes`, `Runner`, `Fills`, `Mixing`, `Rows`, `Held`. From `Ground` and a
few laws besides: `Sets` (`Writes`), `Ranges` (`Ranged`), `Pops` (`Cuts`). Not yet: `Lent`,
`Owns`, `Steady`, `Slots`, `Lists`, `Passes`, `Shares`, `Around`, `Asks`.

| bundle | fields | kind | what it is |
|---|---|---|---|
| `Core` | `body` `size` | domain | true of the interpreter by definition (`rfl`): they tie `Machine` to the code of a frame |
| `Core` | `calls` `quiet_keeps` | start | nothing traces, no signal waits, no program holds a frame, the stack is not short; that the question for a signal leaves this is a law of C code |
| `Core` | `usual` `hosted` `enter` | C | `usualPrim`, `openPrim`, `enterPrim`: **the primitives that stop the proof of the frames**. `hosted`: the frame that is opened, with the code of the function (`Core.open_`, a theorem) or with a block that only calls a function in Lean (`Loaned`) |
| `Core` | `forget` | domain | what is not told any more may be anything: a property of the `A` that is chosen |
| `Core` | `alone` | start | no exception of a trace function waits (`traceErr`) |
| `Core` | `deep` `deepen` `depth` `written` | C | a cell gives what was written, and a write in one leaves the others |
| `Core` | `limit` | start | `sys.getrecursionlimit()` |
| `Core` | `locals` | C | `slotGetPrim`, `slotSetPrim`, `slotIntPrim` |
| `Core` | `glob` `built` `record` `prop` `sought` `kind` | start | what the module and the classes hold (`Facts`), or what an instance holds, read by `dictStrPrim`, `attrPrim`, `clsKindPrim`: that they read right is a law of C code |
| `Core` | `glob_keeps` `built_keeps` `sought_keeps` `own_keeps` `holds` `holds_keeps` `same_keeps` | C | reads |
| `Core` | `grows` | C | `Grows` |
| `Core` | `tick` | C | `Gc.tick` 0: `tickPrim`, which counts one object, and each 1024th time writes `due` and `attention`. It is asked where `0 < L.left`, and takes one off: see "The budget" |
| `Core` | `less` | domain | fewer objects can be told than there are before the next alert: a property of the `A` that is chosen |
| `Core` | `list_new` `list_` `dict_new` `dict_` | C | `mkCell`: the new cell is none of those that live. References are identities without end in the logic: an address used again is not seen |
| `Core` | `tables` | C | `Tables` |
| `Core` | `own` | C | `attrPrim`, for a class that is told and a name by which it has no descriptor of a slot (`NoSlot`): the value of a slot is in the cell of the attributes, and no pair shows it. Without `NoSlot` it is false of `__slots__ = ("s", "__dict__")` (`Model.old_own_refused`) |
| `Core` | `bare` | domain | **of every dict that is told**: its pairs are in its own cell (`fwd`: not an instance that was given the `__dict__` of another, nor one whose `__dict__` was made apart, nor a dict that C code of an extension looks at), and what its slots hold is of the values whose end runs no code (`Bare`) |
| `Core` | `classes` `keeping` `hands` `through` | part | `Classes`, `Keeping`, `Hands`, `Through` |
| `Core` | `exc_new` `exc_` `aside` | C | `mkCell`, as `list_new`: the cell of an exception, and that of its attributes, of which nothing is told |
| `Core` | `unsaid` | domain | as `forget`, of an exception |
| `Core` | `easy` | domain | which values are light: their end runs nothing |
| `Core` | `taken` `handled` | C | a cell gives what was written |
| `Core` | `saved` | domain | what is handled is `None`, or an exception that is told |
| `Model.Calm` | `lists` `dicts` `excs` | proved | no hypothesis: what is true of the worlds of the model |
| `Runtime` | `extends Core` | part |  |
| `Runtime` | `leaves` `thrown` `unwinds` `linked` `is_exc` `handles` `drops` `shows` `dicts` `adds` | proved | `runtime_of`, from `Any.Ground`: `caughtAt`, `setContext`, `toExc`, `enterHandler`, `leaveHandler`, `goOn`, `endFrame`, `Dict.begin`, `Dict.finish`, `nextIs`, `mkExc` are followed. The first ones speak of frames and of exceptions that are told |
| `CallLaws` | `quiet` `quiet_keeps` `untraced` `plain` `pos` `empty` `empty_keeps` `room` `room_keeps` `usual` `opens` `deep` `limit` `deepen` `enter` `leave` `dropped` `forget` `var` `glob` `glob_keeps` `built` `built_keeps` `record` `unopened` `calm` `calm_keeps` `let_go` | part | laws of `Ground`, all of them (`call_laws`): those that a call of `append_and_count` uses |
| `Shelves` | `holds` `holds_keeps` `push` | proved | `shelves_told`, from `WorldMemory`, `Follows`, `Spares` and `Undisturbed` |
| `Any.Given` | `laws` | part | `Any.CallLaws` |
| `Any.Given` | `memory` `follows` | domain | `WorldMemory`, the hypothesis on the memory; `Follows`, of the `A` that is chosen |
| `NewFrame` | `=` | C | a definition: the variables of a new frame are a new cell. **Not proved** |
| `Spares` | `=` | C | a definition: `append` leaves the flag `attention`. **Not proved** |
| `Undisturbed` | `=` | start | a definition: nothing else raises the flag during that `append` |
| `Any.Seen` | `quiet` `untraced` `plain` `empty` `room` `usual` `opens` `fresh` `deep` `limit` `clean` `var` `glob` `built` `record` `unopened` `calm` | start | what the primitives answer in one world; `Any.Always` asks it of each world that the steps of a call lead to. **Not proved of any world** |
| `Cells` | `untraced` `unopened` `deep` `limit` `record` | start | five of these; that `append` and six other steps keep them is proved (`Cells.push`, `Cells.steps`) |
| `Unmoved` | `frameObj` `args` `stack` `usual` `opened` `dropped` `var` `look` | C | what C answers after a write in a list is what it answered before. **Not proved**; used by `seen_after` alone |
| `Any.Promises` | `attending` `setPos` `args` `stackLow` `opened` `deepen` `enter` `leave` `dropped` `look` `hailed` `endNone` `rdList` `wrote` `push` | proved | `promises_real`, from the types of the primitives |
| `Any.Ground` | `extends Any.Core` | part |  |
| `Any.Ground` | `quiet` `untraced` `unwatched` | start | no signal waits, nothing traces, no `sys.monitoring`, and the next alert of the count is still to come: `L.left` says how far, 0 included |
| `Any.Ground` | `outer` | domain | `genOuter` holds `None`: the run is in no generator that was resumed where an exception is handled |
| `Any.Ground` | `pos` `back` `handling` `seen` `waits` `shape` `exc_aside` | C | a cell of the interpreter that is written or made leaves what is told, but for what `handling` writes, which is told; `waits`: written, then taken |
| `Any.Ground` | `leave` `dropped` | C | `leavePrim`, `dropFramePrim`: a frame that is told ends `.clean`, since its variables are `Quiet` |
| `Any.Ground` | `settled` | domain | the frames that are told are no generator's, nor called by one that runs |
| `Any.Ground` | `mark` | C | `markPos`: the position stands in the frame, beyond the variables |
| `Any.Ground` | `data` `exc_traced` `exc_linked` | C | `rdExc`, and the two writes in the cell of an exception: its traceback and its context, whose end is told to run no code |
| `Any.Ground` | `trace` | C | `mkObj` of a traceback: one object |
| `Any.Ground` | `unsave` | domain | what is told of the end of a value may be left unsaid |
| `Any.Ground` | `is_keeps` `holds_one` `more_keeps` `held_keeps` `keys_keeps` `text_keeps` | C | reads, and counts of references |
| `Any.Ground` | `sub` | start | a class of `Facts.mild` is one of exceptions |
| `Any.Ground` | `let_go` | C | `letGoPrim`, as in `Handles` |
| `Any.Ground` | `ends` | C | `letEnd` of a value that is `Quiet`: no code runs, and what is told stays |
| `Any.Ground` | `raise_new` `raise_` | C | `mkCell`, as `exc_new` and `exc_`, for an exception that the interpreter raises itself: its own attributes come from its arguments (`excInitFields`), or are `name` and `obj` of an `AttributeError`, for an object that is told (`Extras`) |
| `Any.Ground` | `puts` | C | `putAtPrim`, as `put` of `Fields`, over any value that is told: a list may end there, as in `ends`; or it gives up (an integer that has the hash of the name) |
| `Any.Ground` | `lost` `find_keeps` `spot` `spot_keeps` | C | `dictStrPrim`, `strAtPrim`: a name that is not there, the place of one that is; or it gives up |
| `Any.Ground` | `alone_keeps` | C | `aloneFwdPrim`: reads. Whatever it answers, `takeBack` does nothing to a dict whose `fwd` is empty (`told_back`) |
| `Any.Ground` | `class_` | start | the record of a class says what `clsKind` says, bit by bit (`__dict__`, `__setattr__`, `__getattribute__`, `__getattr__`), and its name. `LeanPythonTest/Runtime.lean` compares the two for every class of a program, each bit being there and not there |
| `Any.Ground` | `args_` | C | `rdExc`: the cell of an exception gives the arguments that were written |
| `Any.Ground` | `empty` | start | `T` holds of the table of no key |
| `Any.Ground` | `cut` | missing | the loop of `setContext` that cuts a cycle of contexts: `partial`, **no equation**. It runs where something besides the caller holds the exception that is raised (`heldHere`). Asked from what is handled only, as it is called |
| `Any.Ground` | `begin_` `fill` `odd` | missing | as in `Shows` |
| `Any.Ground` | `dicts` `adds` | part | `Dicts`, `Adds`, this one **given** that `nextIs` leaves what is told, which is proved |
| `Any.Stands` | `code_is` | C | `rdFunc`, then its code object: a cell gives what was written |
| `Facts` | `funcs` `names` `records` `classes` `props` `limit` | start | tables of what is told |
| `Any.Hosts` | `native_` `native_is` | C | `mkU`, then `rdFn`: the cell of a function in Lean gives what was put there, until another one is told |
| `Any.Hosts` | `wait_` `taken_is` `taken_` | C | `mkU`, then `takeBody`: the cell of the program gives it once, when the program begins, and does not hold it any more |
| `Any.Hosts` | `current_is` | C | `curFrame.get`: the frame that `enter` has put there, until it is no longer told |
| `Any.Writes` | `put_` | C | `Cell.modify` with `Array.set!`: the cell of the list has the new items, and every other cell what it had. Asked only where what is written over, and what goes in, end without code: without that no world has it (`Model.old_write_refused`) |
| `Sets` | `holds` `holds_keeps` `order_keeps` `write` `let_go` `easy` | proved | `told_sets`, from `Ground` and `Writes` |
| `RangeRecords` | `meta_` `native` `noNew` `tpNew` `mixed` `builtin` `keeps` `owner` `owner'` `others` `fn` | start | `range`, as the interpreter has made it: as in `Ranges` |
| `Any.Ranged` | `extends RangeRecords` | part | `RangeRecords` |
| `Any.Ranged` | `newR` `initR` | start | the records of `range.__new__` and `range.__init__`, among the facts of the run |
| `Any.Ranged` | `cls` `new_` `init_` | start | what is read of `range`: the same all along, nobody writes in a built-in class |
| `Any.Ranged` | `sub` | proved | `sub_range`, where `c` is the class `range`: it is its own subclass. There is such a `c`: `range_class` |
| `Any.Cuts` | `last_` | C | `Cell.modify` with `Array.pop` |
| `Any.Cuts` | `mid_` | C | `Cell.modify` with `arrErase`, one move in C: what stood after the item is one place nearer |
| `Walk` | `small` | domain | keys, values or pairs of a `dict`, not of an `OrderedDict` |
| `Walk` | `quiet` `stands` `reads` | start | nothing waits; what the cells of the iterator and of the dict hold |
| `Walk` | `quick` | C | `iterStepPrim`: it gives nothing and changes nothing, or gives what stands at the place and moves on. Tried on 3000 walks through dicts with holes (`LeanPythonTest/DictLoop.lean`); the way in Lean is proved to give the same (`does_next_dict`) |
| `Walk` | `quiet_keeps` `stands_keeps` `reads_keeps` `moves` `finish` | C | `Cell`. They hold together (`walk_model`), and in the worlds of `Ground`, on one machine, with a world to begin with (`Model.walk_ground`, `Model.walk_world`, `VM/KernelWalkModel.lean`): that machine writes the place of the iterator in the cell of a list. It shows that no law is against another, not that the C does this |
| `Counted` | `quiet` `room` `outer` `inner` | start | **a candidate, adopted by nobody** (`docs/text-loop.md`): nothing waits, the stack is not low, what the cells of `enumerate` and of the iterator of the text hold |
| `Counted` | `quick` | C | candidate. `iterStepPrim`, for `enumerate` of a text: it gives nothing and changes nothing, or the number and the character, and moves on. Tried in `LeanPythonTest/TextLoop.lean`; the way in Lean is proved to give the same (`does_next_counted`) |
| `Counted` | `quiet_keeps` `room_keeps` `moves` `counts` `finish` `lends` `puts` | C | candidate. `Cell`. They hold together and with `Ground`, with a world to begin with (`Model.counted_world`, `VM/KernelTextLoopModel.lean`) |
| `IntClass` | `is` `noStr` `noType` `noBool` `meta_` `native` `cls` | start | candidate. `int`, as the interpreter has made it; its address is none of three others |
| `IntClass` | `cls_keeps` | C | candidate. `Cell` |
| `IntSeen` | `is` `noStr` `noType` `noBool` `meta_` `native` `cls` | start | candidate (`docs/text-loop.md`). As `IntClass`, wherever something is told: nobody writes in a built-in class |
| `PlainRecords` | `meta_` `native` `noNew` `tpNew` `mixed` `builtin` `keeps` `owner` `owner'` `others` | start | candidate. `enumerate`, as the interpreter has made it, and its address is none of eight others. Read in the interpreter by `LeanPythonTest/TextCall.lean` |
| `Plainly` | `extends PlainRecords` | part | `PlainRecords` |
| `Plainly` | `room` `room_keeps` `cls` `cls_keeps` `new_` `new_keeps` `init_` `init_keeps` `newD_` `newD_keeps` `initD_` `initD_keeps` | proved | `told_plainly`, from `Ground` and `PlainSeen` |
| `Any.PlainSeen` | `extends PlainRecords` | part | `PlainRecords` |
| `Any.PlainSeen` | `newR` `initR` | start | candidate. The records of `enumerate.__new__` and of its `__init__`, among the facts of the run |
| `Any.PlainSeen` | `cls` `new_` `init_` | start | candidate. What is read of `enumerate`: the same all along |
| `Turns` | `beside` | C | candidate. The two cells of an iterator that `enumerate` has just made are written by its own turns only: each law of `Ground` leaves them. `mkU` gives a new cell. With `Ground` and a world to begin with: `Model.call_world` (`VM/KernelTextCallModel.lean`) |
| `Turns` | `counted` | part | `Counted` |
| `Any.Questions` | `keeps` | C | `Roomy.asks`: the question to the system changes nothing of what is told |
| `Any.Questions` | `cap` | proved | `above_cap`: more than 64 GB is refused before the system is asked (`questions_iff`) |
| `Offers` | `there` | start | the module has the value under that name. Proved from `Ground` and `Facts.names`: `told_has` |
| `Offers` | `keeps` | C | `dictStrPrim`: a read |
| `Offers` | `holds` | domain | something else holds the module (`sys.modules`, a name that the run does not write): to let go of it ends nothing |
| `Any.Mods` | `let_go` | domain | the same, for the modules of a run. `Model.mods` holds because no module ends loudly in that memory: it shows no more than that no law is against another |
| `Optional` | `usual` `nkw` `var` `kws` `cells` `caps` `own` `few` | domain | positional parameters only, nothing captured, no C function in the place of the code, no more default values than parameters |
| `Any.LeavesOut` | `short` `plain` | C | `usualPrim` refuses a call that has not all its arguments, `plainPrim` takes it while nobody watches. Tried on the functions of the modules that are loaded (`LeanPythonTest/LeftOut.lean`) |
| `Any.LeavesOut` | `data` | start | the cell of the function holds its code and its default values. They hold with `Ground` in one memory: `Model.leavesOut` |
| `Stand` | `near` `inside` `same_` `left` `keys_` | proved | `stand_start`, `Stand.written` |
| `Any.Holds` | `keep_` `waits` | proved | `holds_all`: the end of `holding` is an instruction of no effect that names the value; the type of the primitive says that the world is as it was (`keepOn_state`) |
| `Any.Binds` | `found` | C | `methStr` (`attrPrim`) for a function that the class has: that function, or nothing. Tried on eleven kinds of instances (`LeanPythonTest/Bind.lean`) |
| `Any.Binds` | `found_keeps` | C | reads, where no extension watches the classes |
| `Any.Binds` | `gone` | C | `letGo`, a decrement: the end of a value whose end runs no code (`X.quiet`), as `ends` says of `letEnd` |
| `Any.Loads` | `quiet` | start | nobody asks for attention while the module is imported (a signal, another thread, the collector) |
| `Any.Loads` | `quiet_keeps` `pos_keeps` | C | a read, and the write of the place |
| `Any.Loads` | `watched_` `nobody` | start | no extension watches the functions, and nobody the instructions (`funcWatch`, `Compile.observing`) |
| `Any.Loads` | `blank_keeps` `new_` `made` | C | `mkU`: a new cell is none of those that are told, and is told from there on. `made` **of the functions whose code is in the list `F`**, those of the `def`s of the module: of every function the laws were false together, by Cantor's argument, for a code may hold a function of the world (`Origin.tree`); from the first version of these laws to 1 January 2027 the theorems on the import said nothing of a module with a `def` (`LeanPythonTest/Cantor.lean`, `every_code`; `not_listed`, `nested`: what the same proof gives now, that some codes are outside of `F`; each has a tree, in itself or in a `def` inside, and the codes of a text have none) |
| `Any.Loads` | `holds` | C | the cell of a function that was made holds what it was given, whatever was made and written since |
| `Any.Loads` | `ask_` `ask_keeps` | C | `dictStr` in the dict of the module, for a name that is told |
| `Any.Loads` | `write_` | C | `putStr` of any value, under a name that has nothing or a light value: it ends, the name finds the value, and every other name, function, alias and list is as it was. To let go of a light value runs no code. Asked only where no extension watches the dict (`PyDict_Watch`: what it calls could write any name) and where the keys of the dict are plain texts. Tried for constants, and for modules, classes, functions and objects, over nothing and over each light value |
| `Any.Listed` | `fresh_` `list_` `content_` | C | `mkU` of an array of light values, and the read of that cell: it is none of the lists that are told of, all that was told stays, and it holds what it was given for as long as it is told of. `Gc.tick` before it is `Any.Notes.tick_` |
| `Header.Bare` | `hash` `kw` `ns` `caps` | domain | the `def`s that are spoken of: their defaults are constants, no parameter by name only has a default, they stand in no class and in no function. `hash`: `Nm.of_hash` |
| `Header.Plain` | `extends d.Bare` `note` | domain | their annotations are constants, or they have none |
| `Header.Noted` | `extends d.Bare` `note` | domain | their annotations are those of which `Note` speaks: constants, names, `X[Y]`, `X[Y, Z]` |
| `Any.Notes` | `loads` | part | `Any.Loads`, while the count of the objects and the aliases stay as they are |
| `Any.Notes` | `odd_` | start | the names of the module are a plain dict, as those of every module: nothing stands behind it (`oddOf`). Whether some code before had something else among its names (`oddSeen`), as a class `X[T]` of `typing` does, is not asked |
| `Any.Notes` | `built_` | start | the built-in names find what `builtins` holds when the import begins: `int`, `list`… |
| `Any.Notes` | `plain_` `kind_` `own_` `ends_` | start | what the classes hold: the metaclass is `type`, which has neither `__getitem__` nor `__class_getitem__`; `X` has a `__class_getitem__` written in Lean; `types.GenericAlias` has no finalizer. Read of the running interpreter for `list`, `dict`, `tuple`, `set`, `frozenset` (`LeanPythonTest/Notes.lean`) |
| `Any.Notes` | `hands_` | start | the record holds the function that `regClass` puts there, which gives both to `aliasHook`: `taking_to_alias` for the function; that the record holds it is only seen by what it gives |
| `Any.Notes` | `hook_` | start | `aliasHook` holds `mkAlias`, as `initGeneric` writes; no test compares the function, only what it gives |
| `Any.Notes` | `type_` | start | the class `type` is built in and has no `__getattribute__`: read of the running interpreter before the import, also after `import typing` (`LeanPythonTest/Notes.lean`). No assignment gives it one; who writes in the dict of `type` itself and then calls `PyType_Modified` of the C API (`ctypes`, an extension) can, and of such a run nothing is said. That `getattr?` of a class is then `objAttr` is a theorem (`seek_look`) |
| `Any.Notes` | `low_` | domain | some of the stack is left |
| `Any.Notes` | `odd_keeps` `low_keeps` `built_keeps` `kind_keeps` `own_keeps` | C | reads |
| `Any.Notes` | `tick_` | C | the count of one object: nobody looks up before the 1024th |
| `Any.Notes` | `dict_keeps` `new_` `made_` `held_` | C | `mkU`, for the dict and for the record of an alias: a new cell is none of those that are told, and holds what it was given |
| `Tools.Right` | `cls_` | start | the class `types.GenericAlias` has the cell that `Tools` says |
| `Tools.Right` | `apart` | domain | the class is not `type`, for which `getitem` has a branch of its own |
| `Topmost` | `obj` `into` `globals` `same` | domain | the frame of a module, whose built-in names are those that `__builtins__` says, where it says something |
| `Facts.ListMethod` | `cls` `found` `record` | start | the class `list` has the method, and its record holds the function that `regS` puts there: read of the running interpreter by a test, but for the function itself, which no test compares |
| `Facts.TextMethod` | `cls` `found` `record` | start | the same of the class `str` |
| `Roomy` | `asks` | C | the question to the system whether there is room (`sizeOk.tryRoom`: `mmap`, then `munmap`), from 2 MB on, changes nothing of what is told |
| `Roomy` | `grows` | C | looking at what a text will take when it grows (`textGrowth`: its count, its size, its room) changes nothing of what is told: it reads, and writes nothing |
| `Signed` | `least_` `npos` `names` | proved | `Signed.of` with `decide`: what `parseSig` reads in one text that stands in the source (`signed_pop`, `signed_remove`, `signed_copy`, `signed_strip`) |
| `Pops` | `holds` `holds_keeps` `got` `got_keeps` `last` `mid` | proved | `told_pops`, from `Ground` and `Cuts` |
| `Core` | `unhost` | domain | as `forget`, of that cell and of the frame that runs |
| `Facts` | `hosts` | domain | programs in Lean that hold alone nothing whose end runs code: a closure is not looked into, so it is said of it where the theorem is used, **of that closure and not of all**: of one that alone holds an instance with `__del__` it is false (`Model.old_wait_program_refused`); and there is a program that holds nothing and of which it is false too, that which reads the one that waits and does something else (`not_hosted`, `LeanPythonTest/Cantor.lean`) |
| `Facts` | `kept` | domain | the functions in Python that something else than what is told holds for the whole run, so that a variable may let go of one. False of a function that only the variable holds |
| `Facts` | `mild` | domain | the classes of the exceptions that the run may raise |
| `Facts` | `tame` | domain | the classes whose instances end without running code: no `__del__`, no weak reference to one of them, with a callback or without |
| `ClassFacts` | `kind` `has` `new_` `init` `keeps` `name` `ordinary` | start | tables of what is told |
| `Callee` | `mixed_` `weighted_` `getter_` | start | the code that the compiler gave (`LeanPythonTest` reads it), and the module of the function |
| `Callee` | `class_` `simple` `property_` `weigh_` `len_` | start | `LeanPythonTest/Runtime.lean` reads them in the interpreter |
| `Callee` | `names` `append_` | domain | the names are different ones, and their hashes are right; decidable for given names |
| `Callee` | `tame` | start | `Gate` has no `__del__` |
| `Module` | `extends Callee` | part | what a call of `mixed` finds; the rest is for `run`, and `mixed_told` does not ask for it |
| `Module` | `run_` `init_` | start | as `mixed_` |
| `Module` | `new_` `gate_` `mix_` `error_` | start | as `class_` |
| `Module` | `ordinary` | start | `Gate` is made by a class statement with nothing special (`Ordinary`): no `__slots__`, no metaclass, no `__del__` |
| `Module` | `other` `keys` | domain | as `names` |
| `Any.Raising` | `=` | proved | `raising_of`, for a class called by its name with one constant, where `Facts.Keeps` says that the class only keeps its arguments: `ValueError(…)` makes **a new exception, another one in each world**, with these arguments, and leaves what is told as it was |
| `Errors` | `exc_new` `exc_` | C | as in `Core` |
| `Keeping` | `cls` `new_` `init_` `newD_` `initD_` `keeps` `owner` `others` | start | the record of the class, its `__new__` and its `__init__`, found by `lookupMro`: those of `BaseException`. True of `ValueError`, `KeyError`, `TypeError`…, not of `StopIteration`, `ImportError`, `OSError` (`LeanPythonTest/Runtime.lean`) |
| `Keeping` | `first` | start | this `__init__` is the one that the interpreter kept when it started (`excInit`), compared by `samePtr` |
| `Keeping` | `new_keeps` `init_keeps` `first_keeps` | C | `lookupMro`, `samePtr`: reads, where no extension watches the classes |
| `Keeping` | `cls_keeps` `newD_keeps` `initD_keeps` | proved | `get_keeps`: a read of a cell |
| `Leaves` | `pos` `leave` `back` `wait` | C | writes in cells and in the frame that ends |
| `Leaves` | `other` | proved | `get_keeps`: a read of a cell |
| `Leaves` | `look` | proved | `hasFrameObj_state` |
| `Leaves` | `drop` `go` | proved | `ground_leaves`: `endFrame`, `goOn`; that no finalizer runs is a choice of domain (`dropped` of `Any.Ground`) |
| `Still` | `quiet` `untraced` `plain` | start | nothing traces, no signal waits, no program holds the frame |
| `Still` | `quiet_keeps` `pos_keeps` | C | reads, and the write of the place |
| `Still` | `untraced_keeps` | proved | `get_keeps`: a read of a cell |
| `Still` | `plain_keeps` | proved | `hasFrameObj_state` |
| `Steady` | `extends Still` | part |  |
| `Steady` | `depth_keeps` `enter_keeps` | C | reads and writes of cells that `P` does not speak of |
| `Steady` | `deep_keeps` `limit_keeps` | proved | `get_keeps`: a read of a cell |
| `Unwinds` | `caught` | proved | `ground_caught`: `caughtAt` writes the traceback, which is one object: from the worlds before to those after |
| `Named` | `there` | start | the module or the built-in names have it |
| `Named` | `keeps` `keeps'` | C | `dictStrPrim` |
| `Calls` | `extends Still` | part |  |
| `Calls` | `empty` `empty_keeps` | C | `argArrPrim` |
| `Calls` | `room` | start | the stack of the thread is not short |
| `Calls` | `room_keeps` | C |  |
| `Enters` | `opened` | C | `usualPrim`, `openPrim`, and the depth below the limit at the start. Proved from `Runtime`: `held_enters` |
| `Enters` | `still` `still'` | part | `Still` |
| `Enters` | `ended` `look` `traced` `back` `back'` | C |  |
| `Enters` | `alone` | start | `traceErr` is empty |
| `Enters` | `calm` `kept` | part | `Leaves`; `calm` of the depth and of `R` together (`held_calm`) |
| `Quits` | `unwinds` | part | `Unwinds`, then `Still`, and `traceErr` empty, of the worlds after it |
| `Quits` | `traced` `back` | C |  |
| `Quits` | `calm` `kept` | part | `Leaves` |
| `Lent` | `extends Enters` | part |  |
| `Lent` | `code` | start | the body of the function |
| `Lent` | `grows` | part | `Grows` |
| `Lent` | `var` `var_keeps` | C | `openPrim` puts the argument there |
| `Lent` | `held` `again` | domain | `R` keeps what the caller has to know after the call |
| `Owns` | `extends Grows` | part |  |
| `Owns` | `calls` | part | `Calls` |
| `Owns` | `var` `row` `holds` | start | what the variable and the two lists hold |
| `Owns` | `var_keeps` `row_keeps` `holds_keeps` | C | reads |
| `Ranges` | `room` `cls` `new_` `init_` `newD_` `initD_` `sub` `meta_` `native` `noNew` `tpNew` `mixed` `builtin` `keeps` `owner` `owner'` `others` `fn` | start | `range`, as the interpreter has made it |
| `Ranges` | `room_keeps` | C | reads of cells |
| `Ranges` | `cls_keeps` `newD_keeps` `initD_keeps` | proved | `get_keeps`: a read of a cell |
| `Ranges` | `new_keeps` `init_keeps` `sub_keeps` | C | `lookupMro`, `isSubclassRaw`: each one read of C, where no extension watches the classes |
| `Near` | `size` `live` `hints` | start | of each dict that is told; the operations keep it (proved) |
| `Cols` | `extends Near` | part |  |
| `Cols` | `tight` | start | of each dict that is told; the operations keep it (proved) |
| `Keyed` | `all` | domain | keys are texts and integers: no `__hash__` nor `__eq__` of a program |
| `Keyed` | `once` | start | a dict has each key once; the operations keep it (proved) |
| `Kept` | `=` | domain | a dict with these pairs, in order, whatever its table |
| `Tables` | `small` `find` `push` `set` `erase` | C | the bytes of `tab`, which only C reads and writes, are the right table: `findStrPrim`, `seekPrim`, `entryPrim`, `setAtPrim`… |
| `Dicts` | `tables` | part | `Tables` |
| `Dicts` | `right` `reads` | start | what the cell holds |
| `Dicts` | `reads_keeps` `write` `has` `has_keeps` `order_keeps` | C | `Cell`, `hasAtPrim`, `orderlyPrim` |
| `Dicts` | `odd` | missing | the loop of `findIn` after an unsure look (a text and an integer of one hash) is `partial` |
| `Dicts` | `room` | C | there is memory for one more |
| `Dicts` | `let_go` | C | the end of a light value runs nothing (`letGoPrim`) |
| `Dicts` | `easy` | domain | `None` is light |
| `Handles` | `extends Unwinds` | part |  |
| `Handles` | `enter` `leave` | proved | `ground_enter`, `ground_leave`: `enterHandler`, `leaveHandler` |
| `Handles` | `let_go` | C | `letGoPrim`; that no finalizer runs is a choice of domain |
| `Drops` | `leave` | proved | as in `Handles` |
| `Drops` | `let_go` | C | as in `Handles` |
| `Grows` | `still` | part | `Still` |
| `Grows` | `closed` `calm` | start | nobody has replaced `list.append`, no signal waits |
| `Grows` | `calm_keeps` `let_go` | C |  |
| `Grows` | `closed_keeps` | proved | `get_keeps`: a read of a cell |
| `Grows` | `push` | C | `Cell.modify` on the list, and memory for one more |
| `Lists` | `extends Grows` | part |  |
| `Lists` | `steady` | part | `Steady` |
| `Passes` | `wait` | C | `pendErr`, a cell |
| `Passes` | `extends Handles` | part |  |
| `Passes` | `mark` | proved | `ground_passes`: `leftAt` is `markPos` |
| `Passes` | `done` | C | `tbDone`, a cell |
| `Waits` | `=` | C | `pendErr` gives what was put there |
| `Depths` | `=` | C | `depth` gives what was put there |
| `Locals` | `still` | part | `Still` |
| `Locals` | `read` `put` `int` | C | `slotGetPrim`, `slotSetPrim`, `slotIntPrim` |
| `Locals` | `place` | proved | `get_keeps`: a read of a cell |
| `Locals` | `read_keeps` | proved | `slotGet_state` |
| `Slots` | `extends Locals` | part |  |
| `Slots` | `steady` | part | `Steady` |
| `Fields` | `dict` | part | `Dicts` |
| `Fields` | `kind` `bare` | start | an ordinary class that has nothing by these names |
| `Fields` | `bare_keeps` `own` `own_keeps` `find` `find_keeps` `put` `more_keeps` `held_keeps` | C | `clsKindPrim`, `attrPrim`, `dictStrPrim`, `putAtPrim` |
| `Fields` | `asks` | start | `eqHook` has `eqv` |
| `Fields` | `asks_keeps` | proved | `get_keeps`: a read of a cell |
| `Fields` | `here` | domain | as `bare` of `Core` |
| `Fields` | `next` | missing | `nextIs` is a definition: `nextIs_key` has the other half |
| `Fields` | `next_keeps` | proved | `ground_next` |
| `Fields` | `kind_keeps` | proved | `clsKind_state` |
| `Adds` | `extends Fields` | part |  |
| `Adds` | `hash` | domain | the hash that the compiler put with a name |
| `Adds` | `name` | domain |  |
| `Adds` | `fill` | missing | that the table which a dict began with is right for the key that comes next: a fact on the keys shared by the instances of a class |
| `Adds` | `none_` `none_keeps` | C | `putAtPrim` |
| `Adds` | `learn_keeps` `share_keeps` | missing | `learn`, `shareIn`: definitions over cells |
| `Making` | `adds` | part | `Adds` |
| `Making` | `still` | part | `Still` |
| `Making` | `self_` `one` `two` `var_keeps` | C | `openPrim` puts the arguments there |
| `Inits` | `extends Enters` | part |  |
| `Inits` | `code` | start | the body of the function |
| `Inits` | `making` | part | `Making` |
| `Inits` | `held` `again` | domain | `R` keeps what the caller has to know after the call |
| `Ctx.Own` | `once` `none_` | start | the lists are so many cells, and none is one of the three where the interpreter writes at each call |
| `Asked.Whole` | `named` `cells` `len` | start | it speaks of the program, not of the world; of `call_together` alone, for the small machine: the functions of the module have names and cells of their own, none is called `len`, and the bodies are such as the reader gives (`readBody_plain`) |
| `Asked.Kept` | `own` `some_` `all` | start | inside the proof of `call_runs`: `Ctx.Own` and `Told`, in one; the steps keep it |
| `Asked.Cells` | `once` `frames` `other` `none_` | start | of `call_together` alone, for the small machine: cells for lists and for frames without end, all different, and none of the three where the interpreter writes at each call |
| `Asked.Ready` | `next` `flag` `coming` `owed` `lists` | start | a world of the small machine where a call may begin; `call_together` makes one |
| `Names` | `calls_` `seen_` `cell_` `fail_` | start | nothing of the class stands at these names |
| `Names` | `once` | domain | they are four names |
| `Before` | `keyed` `calls_` `seen_` `cell_` `fail_` | start | the attributes that the instance has; proved after `__init__` (`fresh_before`) |
| `Before` | `easy` `fits` `fits'` | domain |  |
| `Inside` | `fields` | part | `Fields` |
| `Inside` | `grows` | part | `Grows` |
| `Inside` | `calls` | part | `Calls` |
| `Inside` | `var` `holds` | start |  |
| `Inside` | `var_keeps` `holds_keeps` | C | reads |
| `Inside` | `place` | proved | `get_keeps`: a read of a cell |
| `Length` | `named` | start | `len` is the built-in function |
| `Throws` | `wait` | C | `pendErr`, a cell |
| `Throws` | `made` | proved | as `Any.Raising`: some exception, which the world decides |
| `Throws` | `linked` | proved | `ground_linked`: `setContext`, but for `cut` of `Any.Ground` |
| `Throws` | `handled` | C | a read |
| `Gated` | `extends Enters` | part |  |
| `Gated` | `code` | start | the body of the function |
| `Gated` | `inside` | part | `Inside` |
| `Gated` | `length` | part | `Length` |
| `Gated` | `throws` | part | `Throws` |
| `Gated` | `quits` | part | `Quits` |
| `Gated` | `held` `again` `again'` | domain | `R` keeps what the caller has to know after the call |
| `Hands` | `clear` `room` | start | no refusal waits; the stack is not short |
| `Hands` | `hook` | start | `funcHook` has `callFunc` |
| `Hands` | `clear_keeps` `room_keeps` | C | reads |
| `Hands` | `hook_keeps` | proved | `get_keeps`: a read of a cell |
| `Property` | `look` | start | the class has a property there |
| `Property` | `found_keeps` | C | reads |
| `Property` | `kind_keeps` | proved | `clsKind_state` |
| `Through` | `wait` | C | `pendErr`, a cell |
| `Through` | `other` | domain | the exception is no `AttributeError` |
| `Through` | `other_keeps` | C | `isSubclassRaw`: one read of C |
| `Shares` | `hands` | part | `Hands` |
| `Shares` | `push` | C | as `Grows` |
| `Shares` | `holds` | start |  |
| `Shares` | `holds_keeps` `wait` | C |  |
| `Reader` | `prop` | part | `Property` |
| `Reader` | `hands` | part | `Hands` |
| `Reader` | `own` | start | the instance has nothing at this name |
| `Reader` | `own_keeps` | C |  |
| `Summed` | `extends Enters` | part |  |
| `Summed` | `code` `size` `holds` | start | the function, and the integers of the list |
| `Summed` | `locals` | part | `Locals` |
| `Summed` | `calls` | part | `Calls` |
| `Summed` | `length` | part | `Length` |
| `Summed` | `holds_keeps` | C |  |
| `Summed` | `turns` `sums` | domain | which integers a variable may have; all are `Quiet` |
| `Summed` | `held` `again` | domain | `R` keeps what the caller has to know after the call |
| `Mixes` | `size` | start | the function |
| `Mixes` | `locals` | part | `Locals` |
| `Mixes` | `calls` | part | `Calls` |
| `Mixes` | `dict` | part | `Dicts` |
| `Mixes` | `grows` | part | `Grows` |
| `Mixes` | `holds` | start |  |
| `Mixes` | `holds_keeps` `same_keeps` | C |  |
| `Mixes` | `same` | proved | `Value.is_handle` |
| `Mixes` | `length` | part | `Length` |
| `Mixes` | `target` | part | `Named` |
| `Opened` | `extends Enters` | part |  |
| `Opened` | `code` | start | the body of the function |
| `Opened` | `mixes` | part | `Mixes` |
| `Opened` | `summed` | part | `Summed` |
| `Opened` | `reader` | part | `Reader` |
| `Opened` | `gated` | part | `Gated` |
| `Opened` | `passes` | part | `Through` |
| `Opened` | `quits` | part | `Quits` |
| `Opened` | `held` `again` `again'` | domain | `R` keeps what the caller has to know after the call |
| `Around` | `dict` | part | `Dicts` |
| `Around` | `push` | C | as `Grows` |
| `Around` | `holds` | start |  |
| `Around` | `holds_keeps` `same_keeps` | C |  |
| `Around` | `same` | proved | `Value.is_handle` |
| `Asks` | `extends Around` | part |  |
| `Asks` | `prop` | part | `Property` |
| `Asks` | `hands` | part | `Hands` |
| `Asks` | `gated` | part | `Gated` |
| `Asks` | `passes` | part | `Through` |
| `News` | `tick` | C | as in `Core` |
| `News` | `list_new` `list_` `dict_new` `dict_` | C | `mkCell` |
| `News` | `light` | domain | texts, numbers and `None` may go anywhere |
| `Shows` | `tables` | part | `Tables` |
| `Shows` | `begin_` | missing | the shape that `Dict.begin` finds in `Dict.shapes` is right: an invariant of that cell |
| `Shows` | `begin_keeps` `finish_keeps` `next_keeps` | proved | `ground_begin`, `ground_finish` (of a dict that is right: it said so of any, which `begin_` contradicts), `ground_next` |
| `Shows` | `more_keeps` `held_keeps` | C | they count references |
| `Shows` | `fill` | missing | as in `Adds` |
| `Shows` | `odd` | missing | the loop of `Dict.find` after an unsure look is `partial`; the rest of `find` is proved (`Shows.find`) |
| `Ordinary` | `meta_` `native` `noNew` `tpNew` `hasDel` `nslots` `abstract_` `hadNew` | start | a class made by `class C:` |
| `Ordinary` | `bare` `keys_` | start | the keys that its instances share |
| `Classes` | `cls` `new_` `init_` `newD_` `owner` `others` | start | what `class C:` with an `__init__` made |
| `Classes` | `cls_keeps` `newD_keeps` | proved | `get_keeps`: a read of a cell |
| `Classes` | `new_keeps` `init_keeps` | C | `lookupMro`: one read of C, where no extension watches the classes |
| `Runner` | `size` | start | the function |
| `Runner` | `news` | part | `News` |
| `Runner` | `locals` | part | `Locals` |
| `Runner` | `calls` | part | `Calls` |
| `Runner` | `shows` | part | `Shows` |
| `Runner` | `classes` | part | `Classes` |
| `Runner` | `gate_` `mixed_` `value_` | part | `Named` |
| `Runner` | `handles` | part | `Handles`, of any exception of the class that is told |
| `Runner` | `drops` | part | `Drops`, the same |
| `Runner` | `forget` | domain | as `unsaid` of `Core` |
| `Runner` | `tuple_` `list_` `inst` | domain | which values variables, lists and dicts may have; proved from `Runtime`, for `Quiet` |
| `Fills` | `=` | proved | `fills_call`, from `Inits`; in `run_call`, from `Runtime` |
| `Mixing` | `=` | proved | `mixing_call`, from `Opened`; in `run_call`, from `Runtime` |
| `Ready` | `left` | proved | how many objects can still be made: `run_ends` |
| `Ready` | `new` `live` `a_` `b_` `d_` `still` `old` `excs` `handled` | proved | no hypothesis: what the proof of `run_ends` knows before the call of `mixed` |
| `Rows` | `grows` | part | `Grows` |
| `Rows` | `holds` | start |  |
| `Rows` | `holds_keeps` | C |  |
| `Held` | `extends Rows` | part |  |
| `Held` | `var` | start |  |
| `Held` | `var_keeps` | C |  |
| `Any.Unread` | `laws` | part | every law of `Ground`, of a machine with **some** reading of lists: `holds` is asked of that reading, not of the one that runs ([native-length.md](native-length.md)) |
| `Any.Unread` | `keeps` | C | `rdList` leaves what is told; nothing is said of what it reads |
| `Any.Native` | `emitted` | C | what the C of `lenOne` gives in the semantics of `KernelC.lean`, `lenOne` gives: Lean's compiler, `@[extern]`, and the translation of the C |
| `Any.Native` | `shape` | C | the memory of a told list holds a list of as many items (`C.Shape`, `C.Outside`). With `emitted`, and `at_` free, it is `holds` for the sizes, no less: `Model.native_iff` |
| `LeanPython.VM.Kernel.C.Shape` | `closure` `value` `tag` `cell` `held` `array` `shared` `size` `even` `apart` | C | the function, the value, the cell and the array are four objects with counts; the word `m_size` is the size |
| `LeanPython.VM.Kernel.C.Shape` | `open_` | domain | no C code of an extension holds this list; `holds` did not ask it |
| `LeanPython.VM.Kernel.C.Shape` | `room` | start | two objects can still be made |
| `LeanPython.VM.Kernel.C.Outside` | `function` `value` `cell` `array` | C | `lean_dec_ref_cold`: an object that something else holds stays |
| `LeanPython.VM.Kernel.C.Outside` | `number` | C | `lean_big_size_t_to_int` |
| `LeanPython.VM.Kernel.C.Outside` | `room` | C | the allocator: a new block is no block in use |
| `LeanPython.VM.Kernel.C.Outside` | `same` | domain | what an object stands for is told by its own words: a property of the `Big` that is chosen |

## Laws that give one value for many worlds

A field `∀ w, P w → (x w).val = v` names `v` before the world. It cannot hold where `x` makes a cell, or reads a clock or a counter, and `P` stays true. All the fields of this form, by what `x` reads:

| reads | fields | can hold? |
|---|---|---|
| a new cell | `Throws` (was `val`), `Any.Raising`, `News`, `Runtime.list_new` …, `Runtime.open_`, `Enters.opened`, `Misses` | no with one value: each says now "there is", in each world. `Misses` and `raises_getitem` name none |
| a cell that `P` tells of | `reads`, `holds`, `read`, `var`, `row`, `deep`, `limit`, `clear`, `untraced`, `alone`, `Waits`, `Depths` | yes: `P` says what is in it |
| a hook (`funcHook`, `eqHook`) | `hook` of `Hands`; `asks` of `Fields` | yes: written once, when the interpreter starts |
| a record (`rdFn`, `rdCls`, `rdProp`) | `record`, `prop`, `newD_`, `initD_`, `Ranges.cls` | yes, while nobody makes a weak reference to it, or a subclass of the class: the record holds these too. Of a class of the program, whose record learns keys, only `Ordinary` is asked |
| what a signal or another thread writes | `quiet`, `calm`, `closed` | only of a run where no signal comes and no thread waits: `P` stays true at each step, so it speaks of the future too |
| the stack of the processor | `room` of `Calls`, `Hands`, `Ranges` | only if the stack is large enough for as many calls as the recursion limit allows: the depth that `P` tells is a count, and `stackLow` does not read it |
| the collector's counter | `tick`, `quiet` | **no with the same worlds before and after**: `never_quiet`. `Stock.left` and `Life.left` say how many objects can be made: "The budget" |

## The budget

The interpreter counts what may belong to a cycle (`Gc.tick`), and each 1024th time it looks up from the program (`attending`) and runs `runPending` between two statements. The theorems follow runs where it does
not. They said so by two laws, `attending` is false in every world told of and `tick` leaves what is told: **no world at all has both** (`never_quiet`, `Model.old_quiet_refused`), and so the theorems spoke of none.

`left`, of `Stock` and of `Life`, is how many objects can be made, at least, before the next alert. What makes one asks for `0 < left` and takes one off (`Stock.list`, `Stock.dict`, `Stock.exc`, `less`); what reads
keeps it. A theorem on a whole call asks at the start for the number that the program makes, and tells what is left: `runCost` in `run_call`, 3 in `told_twice`, 0 in `left_right_call` and in `mixed_told` when it does
not raise. The machine of `Model` counts as the interpreter does, and has a world with 1023.

What is counted, measured in the interpreter with `Gc.made` around each call, the same three times in a row (`LeanPythonTest/Runtime.lean` has `run` and the primitives, and checks that the alert comes at the object after the budget):

| what | objects |
|---|---|
| a call, with a frame; a tuple; `*args`; a bound method; a loop over integers; `append`, `l[i]`, `d[k]`, `d[k] = v`, `del d[k]` | 0 |
| a list, a dict, a set, a slice, a comprehension; an instance; an exception; a generator (`next`: 0); a function with captured variables (without: 0); a call with `**kw` | 1 |
| **each frame through which an exception goes, that which catches it included**: its traceback | 1 |
| `raise ValueError(…)` caught in its frame; in the caller; in the caller's caller | 2; 3; 4 |
| the same through a `finally` of the same frame | 2: raised again it gets no other traceback. The theorems count one, so their bound is higher there |
| `d[k]` without `k`, caught | 2 |
| `run(shared, fail)`: `(True, False)`, `(False, False)`, `(True, True)`, `(False, True)` | 4, 5, 8, 9 |

It is a bound for one stretch: after an alert `runPending` runs, of which nothing is proved, and the count begins again. A loop that makes a list in each turn has no theorem beyond 1023 turns.
What could be said of the alert instead, and what would be assumed for it: `docs/alert.md`, a study; the theorems keep the condition.

Other cells that a run may change behind a law of the form "stays so":

* `attention` is also written by a signal, by a thread that asks for the turn (the GIL), by `alert`, by the C API; and by the end of an object with a guard or an owner (`guardDead`, `ownerFree`: a generator, a
  weak reference's object, an instance with a finalizer), so by what the program itself lets go of. The laws on the end of a value (`let_go`, `dropped`) are asked of values and frames that have none;
* `refsWait` writes 2 in it when an object of C ends: `attending` is true then too, `hailed` is not;
* the recursion depth: `room`, a count that the theorems follow; the stack of the processor (`stackLow`): not counted, a hypothesis of the start;
* the length of a list: below `0x20000`, asked at each `append`; the size of a dict below `0x10000`;
* `Dict.shapes`, a cache of 256 shapes, is written by displays: only its being right is asked (`begin_`, `shape`). `weakTab` is swept when a list of weak references doubles: `ground_addWeak` follows it. `nextKey` goes up by 2
  for ever and is never compared with a bound;
* the keys that the instances of a class share grow (`learn`): `keys_`, `fill`;
* `gc` turned off changes nothing here: the count and the alert go on.

## What still has no meaning in the logic

* `partial def` that remain and that the evaluator calls: `closeGen`, `stepSub`, `splitExc`, `importModule`… Their results are unknown constants. A proof that meets
  one of them stops there; it does not become wrong. Only what calls itself is unknown: `Dict.find` and `setContext`, `partial` as they are, have equations, and the loops inside them
  (`find.from_`, `setContext.cut`) have none. `cut` alone can have one, in the order that Lean has for `BaseIO` (`MonadTail`); but that order does not tell what never ends from an outcome, so that a proof must also
  say that the walk ends, and any new command in `Eval.lean` makes the compiler order the locals of what follows otherwise: the C is not the same letter for letter. `partial_fixpoint` for `from_` would need the order of `Recur.lean` before `Value.lean`: a new file for `M` under both, and every module compiled again.
* values made by an `initialize`: `excTypes`, so what `excT "ValueError"` is; it is a fact on the start, like what `funcHook` holds. The call of an exception class, through `callAny` and
  `instantiate`, has equations.
* functions reached through a cell (`funcHook`, `attendHook`, built-in functions kept in values; `callV` calls a class without one since 31 December 2026): what the cell holds is a hypothesis on the world. The body of a function made in an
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
* An `if` that is bound (`let start ← if … then … else …`) and followed by two `match` can make that proof fail, or run out of time; not one of them alone. The `if` goes in an `@[inline]` function
  of its own: `superAttr` (`Obj.lean`) needed one while it called `getattr?`, and its machine code had nothing more for it.
