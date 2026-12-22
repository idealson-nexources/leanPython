/- C API: `int` (`Objects/longobject.c`). -/
import LeanPython.VM.Capi.Errors
set_option autoImplicit false

namespace LeanPython.VM.Capi

@[export PyLong_FromLong] def longFromLong (n : USize) : BaseIO USize := toC (.int (Ffi.toI n))
@[export PyLong_FromLongLong] def longFromLongLong (n : USize) : BaseIO USize := toC (.int (Ffi.toI n))
@[export PyLong_FromSsize_t] def longFromSsize (n : USize) : BaseIO USize := toC (.int (Ffi.toI n))
@[export PyLong_FromUnsignedLong] def longFromUnsigned (n : USize) : BaseIO USize := toC (.int n.toNat)
@[export PyLong_FromUnsignedLongLong] def longFromUnsignedLongLong (n : USize) : BaseIO USize := toC (.int n.toNat)
@[export PyLong_FromSize_t] def longFromSize (n : USize) : BaseIO USize := toC (.int n.toNat)
@[export PyLong_AsLong] def longAsLong (p : USize) : BaseIO USize := api (0 - 1) do return maskOf (← asLong p)

end LeanPython.VM.Capi
