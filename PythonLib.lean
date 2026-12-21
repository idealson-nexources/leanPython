/- The part of the standard library that is written in Python, embedded in the executable. -/
import PythonLib.Embed
set_option autoImplicit false

namespace PythonLib

/-- (module name, source) of every file below `PythonLib/src`. -/
def sources : Array (String × String) := python_sources% "PythonLib/src"

end PythonLib
