import LeanPython

def usage : String := "usage: leanPython [-c command | -m module | file | -] [arg ...]\nWithout arguments: interactive session, or a program read from standard input."

/-- Let the main thread's stack grow up to `bytes` (the system maps it on demand): deeply nested
programs and long regular expression matches recurse on it. -/
@[extern c inline "({ extern int getrlimit(int, void*); extern int setrlimit(int, const void*); unsigned long l_[2]; if (getrlimit(3, l_) == 0 && l_[0] < #1) { l_[0] = l_[1] < #1 ? l_[1] : #1; setrlimit(3, l_); } lean_box(0); })"]
opaque growStack (bytes : USize) : BaseIO Unit

def main (args : List String) : IO UInt32 := do
  growStack 0x10000000
  match args with
  | "-c" :: src :: rest => LeanPython.Interpreter.runProgram src "<string>" "" ("-c" :: rest)
  | "-" :: rest => LeanPython.Interpreter.runProgram (← (← IO.getStdin).readToEnd) "<stdin>" "" ("-" :: rest)
  | "-m" :: name :: rest =>
    let some (src, file) ← LeanPython.Interpreter.findModule name | IO.eprintln s!"leanPython: No module named {name}"; return 1
    LeanPython.Interpreter.runProgram src file "" (file :: rest)
  | ["-h"] | ["--help"] => IO.println usage; return 0
  | path :: rest =>
    if path.startsWith "-" then IO.eprintln usage; return 2
    let src ← try some <$> IO.FS.readFile path
      catch _ => pure none
    let some src := src | IO.eprintln s!"leanPython: can't open file '{path}'"; return 2
    LeanPython.Interpreter.runProgram src path (LeanPython.Interpreter.dirOfFile path) (path :: rest)
  | [] =>
    let stdin ← IO.getStdin
    if ← stdin.isTty then
      let some (src, file) ← LeanPython.Interpreter.findModule "_repl" | IO.eprintln usage; return 2
      LeanPython.Interpreter.runProgram src file "" [""]
    else LeanPython.Interpreter.runProgram (← stdin.readToEnd) "<stdin>" "" [""]
