import LeanPython

def usage : String := "usage: leanPython [-c command | -m module | file | -] [arg ...]"

def main (args : List String) : IO UInt32 := do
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
  | [] => IO.eprintln usage; return 2
