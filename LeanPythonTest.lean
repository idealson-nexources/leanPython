import LeanPythonTest.Basic
import LeanPythonTest.Parser
import LeanPythonTest.Interpreter
import LeanPythonTest.Module
import LeanPythonTest.Stdlib
import LeanPythonTest.Crypto
import LeanPythonTest.Dicts
import LeanPythonTest.Places
import LeanPythonTest.Order
import LeanPythonTest.Packed
import LeanPythonTest.Pieces
import LeanPythonTest.Texts
import LeanPythonTest.Recursion
import LeanPythonTest.Kernel
import LeanPythonTest.Resume
import LeanPythonTest.Dict
import LeanPythonTest.Attr
import LeanPythonTest.Mixed
import LeanPythonTest.Run
import LeanPythonTest.Rows
import LeanPythonTest.ListWrites
import LeanPythonTest.ListMade
import LeanPythonTest.Defs
import LeanPythonTest.Notes
import LeanPythonTest.Consts
import LeanPythonTest.Fill
import LeanPythonTest.ListMutate
import LeanPythonTest.TextEqual
import LeanPythonTest.TextStrip
import LeanPythonTest.TextAug
import LeanPythonTest.Divide
import LeanPythonTest.Runtime
import LeanPythonTest.Logic
import LeanPythonTest.Reads
import LeanPythonTest.PureC
-- LeanSpec e2e tests are too slow for #eval (they use the interpreter at
-- elaboration time). They are tested via `lake exe leanPython` in CI instead.
-- import LeanPythonTest.LeanSpec
