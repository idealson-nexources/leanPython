/- The part of the standard library that is written in Python, embedded in the executable.

`PythonLib/cpython` is the library of CPython 3.12.16; `PythonLib/src` holds helpers of this interpreter
and replacements of third-party packages, and comes first. -/
import PythonLib.Embed
set_option autoImplicit false

namespace PythonLib

/-- (module name, source) of every file of the library. -/
def sources : Array (String × String) := python_sources% "PythonLib/src"
def cpythonSources : Array (String × String) := python_sources% "PythonLib/cpython"
/-- (path, bytes as characters below 256) of the data files of the library. -/
def data : Array (String × String) := python_data% "PythonLib/cpython"
/-- The same of `PythonLib/src`: what extension modules are compiled with. -/
def devData : Array (String × String) := python_data% "PythonLib/src"

end PythonLib
