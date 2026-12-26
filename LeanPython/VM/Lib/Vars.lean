/- What the dicts of built-in classes hold in CPython because of their slots, and not here from what the classes do: seen in `vars`, `inspect` and `pydoc`. -/
import LeanPython.VM.Capi.Frame
import LeanPython.VM.Lib.Collections
import LeanPython.VM.Lib.Ctypes
import LeanPython.VM.Lib.Curses
import LeanPython.VM.Lib.Datetime
import LeanPython.VM.Lib.Decimal
import LeanPython.VM.Lib.Pickle
import LeanPython.VM.Lib.Sysmods
set_option autoImplicit false

namespace LeanPython.VM.Vars

/-- Types that are static in C: the dict has no `__module__`, and so their instances have none; the type says it all the same. -/
def static : List String := ("collections.OrderedDict _contextvars.Context _contextvars.ContextVar _contextvars.Token _ctypes.Array _ctypes.CFuncPtr " ++
  "_ctypes.Structure _ctypes.Union _ctypes._CData _ctypes._Pointer _ctypes._SimpleCData _curses.window datetime.date datetime.datetime datetime.time " ++
  "datetime.timedelta datetime.timezone datetime.tzinfo pickle.PickleBuffer weakref.CallableProxyType weakref.ProxyType weakref.ReferenceType") |> (pieces · 32)

/-- Methods that a type has by itself, though they do what those of its base do: one slot of C stands for several names (`tp_richcompare`), or is filled with the
function of `object`. -/
def own : List (String × String) :=
  let order := "__lt__ __le__ __gt__ __ge__"
  let get := "__getattribute__"
  [("collections.OrderedDict", "__iter__ __setitem__ " ++ order), ("_contextvars.Context", "__ne__ " ++ order), ("_contextvars.ContextVar", "__hash__"),
   ("_ctypes.Array", "__buffer__"), ("_ctypes.CFuncPtr", "__buffer__"), ("_ctypes.Structure", "__buffer__"), ("_ctypes.Union", "__buffer__"),
   ("_ctypes._Pointer", "__buffer__"), ("_ctypes._SimpleCData", "__buffer__"), ("datetime.date", get), ("datetime.datetime", get), ("datetime.time", get),
   ("datetime.timedelta", get), ("datetime.tzinfo", get), ("decimal.Context", "__getattribute__ __setattr__ __delattr__"), ("decimal.Decimal", get),
   ("weakref.ReferenceType", order), ("builtins.code", "__ne__ " ++ order), ("builtins.instancemethod", "__ne__ " ++ order), ("builtins.method", get),
   ("builtins.odict_items", "__iter__ __reversed__"), ("builtins.odict_keys", "__iter__ __reversed__"), ("builtins.odict_values", "__iter__ __reversed__")]

/-- Attributes that are of the other kind of descriptor: `member_descriptor` for `getset_descriptor`, or the contrary. -/
def other : List (String × String) :=
  let of := "__name__ __objclass__"
  [("builtins.async_generator", "ag_running"), ("builtins.builtin_function_or_method", "__module__"), ("builtins.classmethod_descriptor", of),
   ("builtins.code", "_co_code_adaptive co_code co_nlocals"), ("builtins.coroutine", "cr_origin"), ("builtins.frame", "f_builtins f_code f_globals f_trace_lines"),
   ("builtins.getset_descriptor", of), ("builtins.instancemethod", "__doc__"), ("builtins.member_descriptor", of), ("builtins.method-wrapper", "__self__"),
   ("builtins.method_descriptor", of), ("builtins.module", "__dict__"), ("builtins.wrapper_descriptor", of)]

/-- The built-in classes by their full names, those above first. -/
partial def classes : BaseIO (Std.HashMap String U) := do
  let .cls o := objectT | return {}
  go {} o
where
  go (m : Std.HashMap String U) (r : U) : BaseIO (Std.HashMap String U) := do
    let cd ← rdCls r
    let mut m := m.insertIfNew (cd.module ++ "." ++ cd.name) r
    for u in ← subsOf r do m ← go m u
    return m

initialize
  let all ← classes
  for n in static do
    if let some r := all[n]? then discard <| (dropStr (← rdCls r).ns "__module__" : M Bool).toBaseIO
  for (n, names) in own do
    if let some r := all[n]? then
      let c := Value.cls r
      for k in names.splitOn " " do
        if let some (.bi _ kind f) ← lookupMro c k then regV c k (.bi k kind (← mkU { ← (f.ref NFn).get with owner := c }))
  for (n, names) in other do
    if let some r := all[n]? then
      for k in names.splitOn " " do
        if let some (.desc member d) := (← rdDict (← rdCls r).ns).getStr? k then regV (.cls r) k (.desc (!member) d)

end LeanPython.VM.Vars
