/- The interpreter inside a program in Lean that has other threads: `lean` itself here. -/
import LeanPython.Interpreter.Core
set_option autoImplicit false

open LeanPython.Interpreter

private def printed (source : String) : IO String := do
  match ← interpret source with
  | .ok lines => return String.join lines
  | .error msg => throw <| IO.userError s!"Python error: {msg}"

private def expect (source expected : String) : IO Unit := do
  let s ← printed source
  if s != expected then throw <| IO.userError s!"expected {repr expected}, got {repr s}"

/-- Objects made, counted and dropped by another thread, with nothing of Python in them. -/
private partial def work (stop : IO.Ref Bool) (n : Nat) : IO Nat := do
  let r ← IO.mkRef (List.range 50)
  for i in [0:200] do r.modify fun l => (l.map (· + i)).reverse
  if ← stop.get then return n else work stop (n + (← r.get).length)

-- a thread that did not initialize the modules, and a system call that gives the turn and takes it back: it waited for ever
#eval show IO Unit from do
  for _ in [0:3] do
    let t ← IO.asTask (prio := .dedicated) (expect "import os\nprint(len(os.listdir('/')) > 0)" "True\n")
    IO.ofExcept (← IO.wait t)

-- C code that calls Python back: it takes the turn, which its thread already has
#eval show IO Unit from do
  let t ← IO.asTask (prio := .dedicated) (expect "import ctypes as c
a = (c.c_int * 5)(3, 1, 5, 2, 4)
f = c.CFUNCTYPE(c.c_int, c.POINTER(c.c_int), c.POINTER(c.c_int))(lambda x, y: x[0] - y[0])
c.CDLL(None).qsort(a, 5, 4, f)
print(list(a))" "[1, 2, 3, 4, 5]\n")
  IO.ofExcept (← IO.wait t)

-- eight threads at once, one program in two ends with an exception: each has its own result
#eval show IO Unit from do
  let ts ← (List.range 8).mapM fun i => IO.asTask (prio := .dedicated) do
    if i % 2 == 0 then expect s!"import os\nx = {i}\nfor _ in range(2000): os.getpid()\nprint(x)" s!"{i}\n"
    else match ← interpret s!"import threading\nt = threading.Thread(target=print, args=({i},)); t.start(); t.join()\n{i} / 0" with
      | .error m => if m != "ZeroDivisionError: division by zero" then throw <| IO.userError m
      | .ok _ => throw <| IO.userError "no exception"
  for t in ts do IO.ofExcept (← IO.wait t)

-- cycles enough for hundreds of collections, which would change the headers of the objects of the other thread
#eval show IO Unit from do
  let stop ← IO.mkRef false
  let t ← IO.asTask (prio := .dedicated) (work stop 0)
  expect "class A: pass\nfor i in range(300000):\n    a = A(); a.a = a\nprint(i)" "299999\n"
  stop.set true
  discard <| IO.ofExcept (← IO.wait t)

-- what cannot be done says so
#eval expect "import gc\ntry: gc.collect()\nexcept NotImplementedError as e: print(e)" "gc.collect is not supported in a program written in Lean\n"
#eval expect "import tracemalloc\ntry: tracemalloc.start()\nexcept NotImplementedError as e: print(e)" "tracemalloc is not supported in a program written in Lean\n"
