/- Start of the executable without the Lean compiler.

`PythonLib/Embed.lean` imports the compiler for what it does while the library is built, so the executable is linked with
it and would start all of its modules: a third of the time of an empty program. The two functions below stand for those of
the same names in Lean's libraries, which are then left out of the link. This file must not import the compiler. -/
set_option autoImplicit false

namespace PythonLib

/-- Instead of the start of the module `Lean`. -/
@[export initialize_Lean] def noStart (_ : UInt8) : IO Unit := pure ()
@[extern c inline "({ extern void lean_initialize_runtime_module(void); lean_initialize_runtime_module(); lean_box(0); })"]
opaque runtimeOnly (_ : UInt8) : BaseIO Unit
/-- Instead of the start of the compiler: of the runtime only. -/
@[export lean_initialize] def startRuntime (_ : UInt8) : BaseIO Unit := runtimeOnly 0

end PythonLib
