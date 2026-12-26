import LeanPython.VM.Lib.Sysmods
import LeanPython.VM.Lib.Posix
import LeanPython.VM.Lib.Codecs
import LeanPython.VM.Lib.Asyncio
import LeanPython.VM.Lib.Etree
import LeanPython.VM.Lib.Sqlite
import LeanPython.VM.Lib.Csv
import LeanPython.VM.Lib.Decimal
import LeanPython.VM.Lib.Pickle
import LeanPython.VM.Lib.Socket
import LeanPython.VM.Monitor
import LeanPython.VM.Lib.InitConfig
/-!
What each interpreter has of its own among the global cells. One interpreter runs at a time: its values stand in the cells,
those of the others are kept (`enterInterp`, `Capi/State.lean`). `interp_cells.txt` says why the other cells are common to all;
`tests/cells.py` fails when a cell is in neither list.
-/
set_option autoImplicit false

namespace LeanPython.VM

initialize do
  for u in [sysModules, sysD, builtinsD] do dictPerInterp u
  perInterp curInterp {}
  perInterp warmMod .none
  perInterp recLimit 1000
  perInterp maxDigits 4300
  perInterp auditHooks #[]
  perInterp patched #[]
  perInterp handedOut #[]
  perInterp dlFlags 2
  -- the settings, of which a new interpreter gets a copy
  madePerInterp givenTable givenTable.get
  madePerInterp places places.get
  perInterp frozenOverride 0
  -- threads, the end
  perInterp threadCount 0
  perInterp threadStack 0
  perInterp exitFns #[]
  perInterp SocketMod.defTimeout (-1)
  perInterp forkHooks (#[], #[], #[])
  -- warnings
  madePerInterp warnFilters firstFilters
  madePerInterp warnOnce (mkDict Dict.empty)
  perInterp warnDefault (.str "default")
  perInterp warnVersion 0
  -- codecs
  perInterp errHandlers {}
  perInterp codecSearch #[]
  perInterp codecCache {}
  perInterp codecReady false
  -- the collector: what is asked of it, and what it says
  perInterp gcEnabled true
  perInterp gcStats (0, 0, 0)
  perInterp gcEvery none
  perInterp gcSince (0, 0)
  perInterp gcAsked (Array.replicate 3 (0, 0, 0))
  perInterp gcDebug 0
  perInterp gcThreshold (.tuple #[.int 700, .int 10, .int 10])
  -- set when the module `gc` is made: they hold its `callbacks` and its `garbage`
  perInterp gcHeard (return false)
  perInterp gcTell fun _ _ _ _ => pure ()
  perInterp showGarbage none
  perInterp legacyKeep fun _ => return 0
  perInterp gcEnd (pure ())
  perInterp someFunc .none
  -- tracing and sys.monitoring
  perInterp traceAll false
  perInterp opcodesSet false
  perInterp opcodesOn false
  perInterp profHook none
  perInterp Mon.tools (Array.replicate 6 .none)
  perInterp Mon.callbacks {}
  perInterp Mon.globals (Array.replicate 6 0)
  perInterp Mon.wide 0
  perInterp Mon.asked 0
  perInterp Mon.wanted 0
  perInterp Mon.marked false
  perInterp Mon.watching false
  perInterp Mon.stamp 0
  perInterp Mon.idle 0
  perInterp frameEval 0
  perInterp Mon.restarts 0
  -- the state of modules that CPython writes in C
  perInterp AsyncioMod.cancelledError .none
  perInterp AsyncioMod.invalidState .none
  perInterp AsyncioMod.currentTasks .none
  perInterp AsyncioMod.scheduledTasks .none
  perInterp AsyncioMod.eagerTasks .none
  perInterp AsyncioMod.taskCounter 0
  perInterp AsyncioMod.coroTypes #[]
  perInterp Etree.factories (.none, .none)
  perInterp CsvMod.limit 131072
  dictPerInterp CsvMod.dialects
  perInterp DecMod.envC {}
  perInterp DecMod.ready false
  perInterp PickleMod.envC {}
  for v in [SqliteMod.converters, SqliteMod.adapters] do if let .dict u := v then dictPerInterp u
  perInterp SqliteMod.baseAdapted false
  perInterp SqliteMod.tracebacks false

end LeanPython.VM
