/- C API: the capsules `_socket.CAPI` (`socketmodule.h`) and `_curses._C_API` (`py_curses.h`). -/
import LeanPython.VM.Capi.Abstract
import LeanPython.VM.Capi.Capsule
import LeanPython.VM.Lib.Socket
import LeanPython.VM.Lib.Curses
set_option autoImplicit false

namespace LeanPython.VM.Capi

private def ready (check : M Unit) : BaseIO UInt32 := return (← leaf 0 do check; return 1).toUInt32
@[export PyLean_curses_setup] def cursesSetup : BaseIO UInt32 := ready CursesMod.setupDone
@[export PyLean_curses_init] def cursesInit : BaseIO UInt32 := ready CursesMod.initialised
@[export PyLean_curses_color] def cursesColor : BaseIO UInt32 := ready CursesMod.colored

initialize startHooks.modify (·.push do
  let t ← calloc 24
  poke t (← typeC SocketMod.sockT)
  poke (t + 8) (← typeC (excT "OSError"))
  poke (t + 16) (← typeC (excT "TimeoutError"))
  offer ["_socket", "socket"] "CAPI" "_socket.CAPI" t
  let t ← calloc 32
  poke t (← typeC CursesMod.windowT)
  for (s, i) in ["PyLean_curses_setup", "PyLean_curses_init", "PyLean_curses_color"].zipIdx do poke (t + 8 * (i.toUSize + 1)) (← symAddr s)
  offer ["_curses"] "_C_API" "_curses._C_API" t)

end LeanPython.VM.Capi
