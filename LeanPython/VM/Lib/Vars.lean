/- What the dicts of built-in classes hold in CPython because of their slots, and not here from what the classes do: seen in `vars`, `inspect` and `pydoc`. -/
import LeanPython.VM.Capi.Frame
import LeanPython.VM.Lib.Ast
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
  "datetime.timedelta datetime.timezone datetime.tzinfo pickle.PickleBuffer weakref.CallableProxyType weakref.ProxyType weakref.ReferenceType " ++
  "_ctypes.PyCArrayType _ctypes.PyCFuncPtrType _ctypes.PyCPointerType _ctypes.PyCSimpleType _ctypes.PyCStructType _ctypes.UnionType " ++
  "datetime.IsoCalendarDate decimal.ContextManager decimal.SignalDictMixin ossaudiodev.oss_audio_device ossaudiodev.oss_mixer_device sys.flags " ++
  "sys.float_info sys.hash_info sys.int_info sys.thread_info sys.version_info Token.MISSING types.GenericAlias types.SimpleNamespace types.UnionType") |> (pieces · 32)

/-- Methods that a type has by itself, though they do what those of its base do: one slot of C stands for several names (`tp_richcompare`), or is filled with the
function of `object`. -/
def own : List (String × String) :=
  let order := "__lt__ __le__ __gt__ __ge__"
  let get := "__getattribute__"
  let put := "__setattr__ __delattr__"
  [("collections.OrderedDict", "__iter__ __setitem__ " ++ order), ("_contextvars.Context", "__ne__ " ++ order), ("_contextvars.ContextVar", "__hash__"),
   ("_ctypes.Array", "__buffer__"), ("_ctypes.CFuncPtr", "__buffer__"), ("_ctypes.Structure", "__buffer__"), ("_ctypes.Union", "__buffer__"),
   ("_ctypes._Pointer", "__buffer__"), ("_ctypes._SimpleCData", "__buffer__"), ("datetime.date", get), ("datetime.datetime", get), ("datetime.time", get),
   ("datetime.timedelta", get), ("datetime.tzinfo", get), ("decimal.Decimal", get),
   ("weakref.ReferenceType", order), ("builtins.code", "__ne__ " ++ order), ("builtins.instancemethod", "__ne__ " ++ order), ("builtins.method", get),
   ("builtins.odict_items", "__iter__ __reversed__"), ("builtins.odict_keys", "__iter__ __reversed__"), ("builtins.odict_values", "__iter__ __reversed__"),
   ("_asyncio.Task", "__new__ __iter__ __await__ __class_getitem__ _asyncio_future_blocking _callbacks _cancel_message _exception _log_traceback _loop " ++
     "_make_cancelled_error _result _source_traceback _state add_done_callback cancelled done exception remove_done_callback result"),
   ("_io.BytesIO", "__iter__"), ("_hashlib.HASHXOF", "digest_size"), ("_abc._abc_data", "__new__"), ("_ctypes.PyCStructType", put), ("_ctypes.UnionType", put),
   ("_multiprocessing.SemLock", put), ("_struct.Struct", put), ("ast.AST", put), ("functools.partial", put), ("_ssl.Certificate", order), ("_ssl.SSLSession", order),
   ("_xxinterpchannels.ChannelID", order), ("builtins.InterpreterID", order), ("decimal.SignalDictMixin", order), ("re.Pattern", order), ("sqlite3.Row", order),
   ("types.GenericAlias", "__ne__ " ++ order), ("types.UnionType", "__ne__ " ++ order), ("typing.ParamSpecArgs", "__ne__ " ++ order),
   ("typing.ParamSpecKwargs", "__ne__ " ++ order)]

/-- Those whose slot `tp_getattro` holds the function of `object`. -/
def ownGet : List String := ("_asyncio.FutureIter _asyncio.TaskStepMethWrapper _multibytecodec.MultibyteCodec _multibytecodec.MultibyteIncrementalDecoder " ++
  "_multibytecodec.MultibyteIncrementalEncoder _multibytecodec.MultibyteStreamReader _multibytecodec.MultibyteStreamWriter _multiprocessing.SemLock " ++
  "_struct.Struct _struct.unpack_iterator _tokenize.TokenizerIter array.array array.arrayiterator ast.AST collections._deque_iterator " ++
  "collections._deque_reverse_iterator collections.defaultdict collections.deque decimal.ContextManager decimal.SignalDictMixin functools.KeyWrapper " ++
  "functools.partial itertools._grouper itertools._tee_dataobject itertools.accumulate itertools.batched itertools.chain itertools.combinations " ++
  "itertools.combinations_with_replacement itertools.compress itertools.count itertools.cycle itertools.dropwhile itertools.filterfalse itertools.groupby " ++
  "itertools.islice itertools.pairwise itertools.permutations itertools.product itertools.repeat itertools.starmap itertools.takewhile " ++
  "itertools.zip_longest mmap.mmap operator.attrgetter operator.itemgetter operator.methodcaller select.epoll unicodedata.UCD " ++
  "xml.etree.ElementTree.Element").splitOn " "

/-- Methods that CPython's type lacks: it finds those of its base, which do the same or refuse (`copyreg` says that the object cannot be pickled). -/
def absent : List (String × String) :=
  [("_ctypes.CFuncPtr", "__init__"), ("array.array", "__init__"), ("builtins.ExceptionGroup", "__init__"), ("builtins.coroutine_wrapper", "__await__ __reduce__"),
   ("builtins.method", "__get__"), ("_elementtree._element_iterator", "__length_hint__ __reduce__ __setstate__"), ("_io.BufferedRWPair", "__reduce__ __reduce_ex__"),
   ("_struct.unpack_iterator", "__reduce__ __setstate__"), ("builtins.anext_awaitable", "__reduce__"), ("builtins.async_generator_asend", "__reduce__"),
   ("builtins.async_generator_athrow", "__reduce__"), ("builtins.classmethod_descriptor", "__reduce__"), ("builtins.memory_iterator", "__reduce__"),
   ("posix.ScandirIterator", "__reduce__"), ("builtins.odict_items", "__repr__"), ("builtins.odict_keys", "__repr__"), ("builtins.odict_values", "__repr__"),
   ("collections._deque_iterator", "__setstate__"), ("collections._deque_reverse_iterator", "__setstate__"), ("builtins.bytes", "__sizeof__"),
   ("builtins.memoryview", "__sizeof__"), ("builtins.tuple", "__sizeof__"), ("mmap.mmap", "__sizeof__"), ("_io.BufferedWriter", "read read1 readable"),
   ("_io.BufferedReader", "writable")]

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
  for (n, names) in absent do
    if let some r := all[n]? then
      for k in names.splitOn " " do discard <| (dropStr (← rdCls r).ns k : M Bool).toBaseIO
  for (n, names) in own ++ ownGet.map (·, "__getattribute__") do
    if let some r := all[n]? then
      for k in names.splitOn " " do giveOwn (.cls r) k
  let plain (b : Value) : IO Bool := match b with | .cls r => if isCls b objectT then pure true else (·.final) <$> rdCls r | _ => pure false
  let weak (c : Value) : BaseIO Unit := do regV c "__weakref__" (← ((← dictDescr.get) c).2)
  -- exceptions made by `PyErr_NewException`, or as a class statement does: their instances have weak references by themselves
  let made (cd : ClassData) : Bool :=
    cd.builtin && cd.module != "builtins" && !(cd.name == "Error" && cd.module == "_csv") && !(cd.name == "SSLError" && cd.module == "ssl")
  for (_, r) in all do
    let cd ← rdCls r
    let c := Value.cls r
    if cd.mro.size > 2 then
      if cd.mro.any (isCls · baseExcT) then
        if made cd then
          let above ← (cd.mro.extract 1 cd.mro.size).anyM fun | .cls b => made <$> rdCls b | _ => pure false
          if !above then weak c
      else if cd.bases.any (isCls · AstMod.astT) then weak c
    -- static types whose base is `object`, or a type that has no subclasses, inherit no `tp_new` (`inherit_special`, `type_ready_set_new`)
    if cd.tpNew matches .unbound && cd.builtin && !cd.openT && cd.bases.size == 1 then
      let ns ← rdDict cd.ns
      if (ns.getStr? "__new__").isNone then
        -- the `__module__` of `biT` is that of the function
        if isCls c biT || (ns.getStr? "__module__").isNone then if ← cd.bases.allM plain then modCls r ({ · with noNew := true })
  -- those below have been made, and have weak references
  if let .cls r := AstMod.astT then modCls r ({ · with hasWeak := false })
  if let some r := all["builtins.ExceptionGroup"]? then
    regV (.cls r) "__module__" (.str "builtins")
    regV (.cls r) "__weakref__" (← ((← dictDescr.get) (.cls r)).2)
  for (n, names) in other do
    if let some r := all[n]? then
      for k in names.splitOn " " do
        if let some (.desc member d) := (← rdDict (← rdCls r).ns).getStr? k then regV (.cls r) k (.desc (!member) d)

end LeanPython.VM.Vars
