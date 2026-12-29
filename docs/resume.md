# A program in Lean that hands a call to the interpreter

A Python function can be translated to a program in Lean, `code : M Value` (PastaLean does that). Some of its calls have no translation: a method that a program may redefine, a property, a
function of a library. This page says how `code` hands such a call to leanPython and goes on after it. The code is `VM/Resume.lean`, its laws are in `VM/KernelResume.lean`, and
`LeanPythonTest/Resume.lean` runs it.

The boundary is **the call of a whole function**. Nothing is resumed in the middle of a block of Python.

## The operations

| | |
|---|---|
| `refusal` | may this thread run Python now? It only reads |
| `hand f args : M Answer` | `call f args`, the function that the interpreter uses, once. `Answer` is `value v`, `raised e` or `refused why` |
| `handRead o n : M Answer` | `o.n`, by `fetch`, the function that the evaluator uses, once: a property, another descriptor or a `__getattr__` runs Python. The same `Answer` |
| `Answer.back : M Value` | goes on with an answer: the value, or the same exception, again on its way |
| `enter f args code : M Answer` | begins `code` from Lean in place of the call `f(*args)` that it was translated from |

There is no second interpreter and no copy of the state. `code` is a computation in `M`, the monad of the interpreter: it runs in the same memory, with the same `Value`s. `hand` is
`callKw` of `Obj.lean`, which looks at the stack that is left and, for a function written in Python, calls what `funcHook` holds: `callFunc`. `callFunc` does the rest, as for any call:
arguments, frame, depth, body, traceback.

Both are `handOver`: an operation of the interpreter, run once, its exception taken. `handRead` stands where Python reads the attribute, and as often: a property may answer something else each
time. Storing in a list or a dict with an ordinary key runs no Python but `__del__`: `setitem` does it, and nothing is handed over.

`code` reads and writes with the operations of the interpreter too: `rdList`, `listPush`…

## What is handed over

* **The function and the arguments, as they are**: `Value`s, that is references. A list is given itself, never what it holds; the function may keep it, compare it with `is`, write in it.
* **Nothing has to be published before the call.** The objects of the interpreter are the only place where the state stands. `code` that keeps what a list holds in a variable of its own has
  to write it back first: nothing here can know of that variable.
* The variables of `code` are not handed over: no Python program can reach them (it has no frame).

## What comes back

* The value: a reference, with its identity.
* Or the exception: the object that was raised, with its traceback, taken from `pendErr`. What was written before it is kept, by `code` as by the function.
* The state: it is there, in the objects. **All that was read before the call is of before.** The function may write in any object that a Python program reaches, by a global name, a closure
  or an attribute, and not only in its arguments (`Gate.other` in the tests has the list from its own object). After a call `code` may keep references, and reads their contents again. What the
  call does write is known from a contract on the function that was called (`callee` in the laws) and from nothing else.
* The output: `print` writes in `sys.stdout`, an object like the others. What Python printed on both sides of a call is in order. A `code` that writes to the file descriptor itself is not.

## Who owns what

| | owner |
|---|---|
| depth (`depth`), frame, position | `callFunc`: it adds one, and puts back what it found, by a value or an exception. `code` writes none of them |
| the turn (the GIL) | whoever began. The thread has it before `enter`, and has it again after a call, which may have given it for a time: another thread may have run Python |
| `pendErr` | empty, except while an exception is on its way. `hand` takes the exception, and `back` puts it again. A program that uses neither, only `call`, has the same effect: the exception then goes through it as through any `M` |
| the exception being handled (`curExc`) | the caller. `code` translated from an `except` clause must set it (`enterHandler`, `leaveHandler`: `docs/kernel.md`) before it hands a call, or `raise` without an object and `__context__` are wrong in the function |
| the end of the objects | the counts of references of Lean. A value that `code` lets go of ends as in a statement: `letEnd`, then `hailed` (`does_expr`) |

## How it refuses

* `turn`: this thread has not the turn. It may touch no object, so it may not even raise.
* `pending`: an exception waits in `pendErr`; the call would lose it.

A refusal runs nothing (`hand_refused`, `enter_refused`). After an effect it would come too late, for nothing could undo the effect. This is why `enter` asks first; `code` does nothing that
makes either true, so that `hand` within it is not refused. `back` makes a `SystemError` of a refusal, for a program that did not go through `enter` but has the turn.

`enter` has a third answer. When the program is traced, profiled or monitored (`sys.settrace`, `sys.monitoring`), it does not begin `code`, which has no lines to show: it calls the Python
function `f`. The region that is interpreted gets larger before the first effect. When a function called by `code` begins to trace, `code` goes on, and only the calls after that are traced.

What Python would refuse is no refusal here: `f` that cannot be called, wrong arguments, too deep a recursion come back as `raised`, like any exception.

## What a run without that call cannot see

A theorem on a translated program with no call may say "the list holds what I wrote": nobody else writes. With one call it may not. The hypothesis is then what the function does with the
list, from the world where `code` has already written.

And what Python can see of `code`, and would not see of the function that it replaces: it has no frame (`sys._getframe`, `inspect.stack`, the traceback of an exception that passes through
it), and does not count in the recursion limit. A program for which this matters must not be translated. No theorem says it.

## Never from another thread by itself

**A Python object must not be given to a task of Lean** (`IO.asTask`, `Task.spawn`), nor put in an `IO.Ref`: Lean marks what is shared so, and the C code of the interpreter counts the
references of its objects as those of one thread. A task that only *held* a list and a function of Python stopped `lean` with a segmentation fault. `refusal` cannot protect from that: the
harm is done before it is asked. A thread that has the turn finds the objects by itself, in the modules.

## The laws

In `KernelResume.lean`, about these very definitions:

| Theorem | What it says |
|---|---|
| `hand_eq` | for any `f`: the outcome of `hand` is that of **one** `call`, with the exception taken; a call that never ends gives no answer |
| `hand_refused`, `enter_refused` | a refusal leaves the world as `refusal` leaves it, and runs nothing |
| `handRead_eq`, `handRead_refused` | the same for reading an attribute: one `fetch`. `attr_eq`: `x.n` in a program is that `fetch`, after a first look that found nothing |
| `ends_property`, `does_handRead`, `ends_handRead` | the class has a property (`Property`): its getter is called once with this very object, and the reading ends as it does, by the value or the exception (`Through`: not an `AttributeError`). `value_read` (`KernelAttr.lean`) is a whole one, both ends |
| `does_hand` | a function written in Python: what is known of `callFunc` with these values is known of `hand` |
| `does_enter` | where nothing refuses and nobody watches, `enter` is `code` |
| `ends_back` | an answer goes on as it came: the value, or the same exception |
| `ends_hand`, `goes_hand`, `goes_back` | **composition**: `hand` then `back` ends as the function does, in the worlds where it ends; the last two where each world decides which exception it is |
| `around_returns` | a write, a call, a write, a read: `code` goes on from the list that the function left |
| `around_raises` | the exception, whichever the world made, comes back as one, the writes before it are kept, the last one is not made |

`callee`, the hypothesis on the function, is a statement on `callFunc`. `mutate_returns` and `mutate_raises` (`KernelCalls.lean`) give it from the body of a function, and an `example` of the
tests composes one with `around_returns`; `ends_enter` gives it for another body.

The other hypotheses are of the runtime. `Hands`: `refusal` answers `none`, some of the stack is left, `funcHook` holds `callFunc`; reading them changes nothing. `Waits`: `pendErr` gives back
what was put there. `Shares`: the law of `listPush`, with its bounds, and that `takeErr` and `pendErr.set` do not touch the list. They are trusted, not proved.

The laws do not say what `refusal` looks at (`Hands` asks for its answer): that it sees a missing turn and a waiting exception is tested, not proved.

Not covered by `does_hand`: what is not a function object (a bound method, a class). `hand` calls them, the tests run a bound method, and `hand_eq` holds; what `call` does with them is not
followed. Nor is what `handRead` does with a `__getattr__`, a `__getattribute__` or another
descriptor: `handRead_eq` holds, and the tests run a `__getattr__`.
