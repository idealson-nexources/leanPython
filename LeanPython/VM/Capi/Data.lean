/- Written by `tools/capi_data.py` from CPython 3.12's headers: do not edit.
Offsets of the fields of its structures, and storage of the data symbols of its C API (filled by `Capi/Core.lean`). -/
set_option autoImplicit false

namespace LeanPython.VM.Capi

namespace Off
abbrev ty.tp_name : USize := 24
abbrev ty.tp_basicsize : USize := 32
abbrev ty.tp_itemsize : USize := 40
abbrev ty.tp_dealloc : USize := 48
abbrev ty.tp_vectorcall_offset : USize := 56
abbrev ty.tp_getattr : USize := 64
abbrev ty.tp_setattr : USize := 72
abbrev ty.tp_as_async : USize := 80
abbrev ty.tp_repr : USize := 88
abbrev ty.tp_as_number : USize := 96
abbrev ty.tp_as_sequence : USize := 104
abbrev ty.tp_as_mapping : USize := 112
abbrev ty.tp_hash : USize := 120
abbrev ty.tp_call : USize := 128
abbrev ty.tp_str : USize := 136
abbrev ty.tp_getattro : USize := 144
abbrev ty.tp_setattro : USize := 152
abbrev ty.tp_as_buffer : USize := 160
abbrev ty.tp_flags : USize := 168
abbrev ty.tp_doc : USize := 176
abbrev ty.tp_traverse : USize := 184
abbrev ty.tp_clear : USize := 192
abbrev ty.tp_richcompare : USize := 200
abbrev ty.tp_weaklistoffset : USize := 208
abbrev ty.tp_iter : USize := 216
abbrev ty.tp_iternext : USize := 224
abbrev ty.tp_methods : USize := 232
abbrev ty.tp_members : USize := 240
abbrev ty.tp_getset : USize := 248
abbrev ty.tp_base : USize := 256
abbrev ty.tp_dict : USize := 264
abbrev ty.tp_descr_get : USize := 272
abbrev ty.tp_descr_set : USize := 280
abbrev ty.tp_dictoffset : USize := 288
abbrev ty.tp_init : USize := 296
abbrev ty.tp_alloc : USize := 304
abbrev ty.tp_new : USize := 312
abbrev ty.tp_free : USize := 320
abbrev ty.tp_is_gc : USize := 328
abbrev ty.tp_bases : USize := 336
abbrev ty.tp_mro : USize := 344
abbrev ty.tp_cache : USize := 352
abbrev ty.tp_subclasses : USize := 360
abbrev ty.tp_weaklist : USize := 368
abbrev ty.tp_del : USize := 376
abbrev ty.tp_version_tag : USize := 384
abbrev ty.tp_finalize : USize := 392
abbrev ty.tp_vectorcall : USize := 400
abbrev ht.as_async : USize := 416
abbrev ht.as_number : USize := 448
abbrev ht.as_mapping : USize := 736
abbrev ht.as_sequence : USize := 760
abbrev ht.as_buffer : USize := 840
abbrev ht.ht_name : USize := 856
abbrev ht.ht_slots : USize := 864
abbrev ht.ht_qualname : USize := 872
abbrev ht.ht_cached_keys : USize := 880
abbrev ht.ht_module : USize := 888
abbrev var.ob_size : USize := 16
abbrev long.lv_tag : USize := 16
abbrev long.ob_digit : USize := 24
abbrev float.ob_fval : USize := 16
abbrev complex.cval : USize := 16
abbrev bytes.ob_shash : USize := 24
abbrev bytes.ob_sval : USize := 32
abbrev bytearray.ob_alloc : USize := 24
abbrev bytearray.ob_bytes : USize := 32
abbrev bytearray.ob_start : USize := 40
abbrev bytearray.ob_exports : USize := 48
abbrev ascii.length : USize := 16
abbrev ascii.hash : USize := 24
abbrev ascii.state : USize := 32
abbrev compact.utf8_length : USize := 40
abbrev compact.utf8 : USize := 48
abbrev uni.data : USize := 56
abbrev tuple.ob_item : USize := 24
abbrev list.ob_item : USize := 24
abbrev list.allocated : USize := 32
abbrev dict.ma_used : USize := 16
abbrev dict.ma_version_tag : USize := 24
abbrev dict.ma_keys : USize := 32
abbrev dict.ma_values : USize := 40
abbrev set.fill : USize := 16
abbrev set.used : USize := 24
abbrev set.mask : USize := 32
abbrev set.table : USize := 40
abbrev set.hash : USize := 48
abbrev set.finger : USize := 56
abbrev set.smalltable : USize := 64
abbrev set.weakreflist : USize := 192
abbrev slice.start : USize := 16
abbrev slice.stop : USize := 24
abbrev slice.step : USize := 32
abbrev meth.im_func : USize := 16
abbrev meth.im_self : USize := 24
abbrev meth.im_weakreflist : USize := 32
abbrev meth.vectorcall : USize := 40
abbrev cfunc.m_ml : USize := 16
abbrev cfunc.m_self : USize := 24
abbrev cfunc.m_module : USize := 32
abbrev cfunc.m_weakreflist : USize := 40
abbrev cfunc.vectorcall : USize := 48
abbrev cell.ob_ref : USize := 16
abbrev exc.dict : USize := 16
abbrev exc.args : USize := 24
abbrev exc.notes : USize := 32
abbrev exc.traceback : USize := 40
abbrev exc.context : USize := 48
abbrev exc.cause : USize := 56
abbrev exc.suppress_context : USize := 64
abbrev excGroup.msg : USize := 72
abbrev excGroup.excs : USize := 80
abbrev excSyntax.msg : USize := 72
abbrev excSyntax.filename : USize := 80
abbrev excSyntax.lineno : USize := 88
abbrev excSyntax.offset : USize := 96
abbrev excSyntax.end_lineno : USize := 104
abbrev excSyntax.end_offset : USize := 112
abbrev excSyntax.text : USize := 120
abbrev excSyntax.print_file_and_line : USize := 128
abbrev excImport.msg : USize := 72
abbrev excImport.name : USize := 80
abbrev excImport.path : USize := 88
abbrev excImport.name_from : USize := 96
abbrev excUnicode.encoding : USize := 72
abbrev excUnicode.object : USize := 80
abbrev excUnicode.start : USize := 88
abbrev excUnicode.end : USize := 96
abbrev excUnicode.reason : USize := 104
abbrev excExit.code : USize := 72
abbrev excOS.myerrno : USize := 72
abbrev excOS.strerror : USize := 80
abbrev excOS.filename : USize := 88
abbrev excOS.filename2 : USize := 96
abbrev excOS.written : USize := 104
abbrev excStop.value : USize := 72
abbrev excName.name : USize := 72
abbrev excAttr.obj : USize := 72
abbrev excAttr.name : USize := 80
abbrev mdef.m_init : USize := 16
abbrev mdef.m_index : USize := 24
abbrev mdef.m_copy : USize := 32
abbrev mdef.m_name : USize := 40
abbrev mdef.m_doc : USize := 48
abbrev mdef.m_size : USize := 56
abbrev mdef.m_methods : USize := 64
abbrev mdef.m_slots : USize := 72
abbrev mdef.m_traverse : USize := 80
abbrev mdef.m_clear : USize := 88
abbrev mdef.m_free : USize := 96
abbrev ml.ml_name : USize := 0
abbrev ml.ml_meth : USize := 8
abbrev ml.ml_flags : USize := 16
abbrev ml.ml_doc : USize := 24
abbrev ts.prev : USize := 0
abbrev ts.next : USize := 8
abbrev ts.interp : USize := 16
abbrev ts.py_recursion_remaining : USize := 28
abbrev ts.py_recursion_limit : USize := 32
abbrev ts.c_recursion_remaining : USize := 36
abbrev ts.recursion_headroom : USize := 40
abbrev ts.tracing : USize := 44
abbrev ts.cframe : USize := 56
abbrev ts.c_profilefunc : USize := 64
abbrev ts.c_tracefunc : USize := 72
abbrev ts.current_exception : USize := 96
abbrev ts.exc_info : USize := 104
abbrev ts.dict : USize := 112
abbrev ts.gilstate_counter : USize := 120
abbrev ts.async_exc : USize := 128
abbrev ts.thread_id : USize := 136
abbrev ts.native_thread_id : USize := 144
abbrev ts.context : USize := 208
abbrev ts.datastack_chunk : USize := 232
abbrev ts.datastack_top : USize := 240
abbrev ts.id : USize := 224
abbrev ts.exc_state : USize := 256
abbrev ts.root_cframe : USize := 272
abbrev errStack.exc_value : USize := 0
abbrev errStack.previous_item : USize := 8
abbrev parser.initialized : USize := 0
abbrev parser.format : USize := 8
abbrev parser.keywords : USize := 16
abbrev parser.fname : USize := 24
abbrev parser.custom_msg : USize := 32
abbrev parser.pos : USize := 40
abbrev parser.min : USize := 44
abbrev parser.max : USize := 48
abbrev parser.kwtuple : USize := 56
abbrev parser.next : USize := 64
abbrev buf.buf : USize := 0
abbrev buf.obj : USize := 8
abbrev buf.len : USize := 16
abbrev buf.itemsize : USize := 24
abbrev buf.readonly : USize := 32
abbrev buf.ndim : USize := 36
abbrev buf.format : USize := 40
abbrev buf.shape : USize := 48
abbrev buf.strides : USize := 56
abbrev buf.suboffsets : USize := 64
abbrev buf.internal : USize := 72
end Off
abbrev tySize : USize := 416
abbrev htSize : USize := 920
abbrev varSize : USize := 24
abbrev longSize : USize := 32
abbrev floatSize : USize := 24
abbrev complexSize : USize := 32
abbrev bytesSize : USize := 40
abbrev bytearraySize : USize := 56
abbrev asciiSize : USize := 40
abbrev compactSize : USize := 56
abbrev uniSize : USize := 64
abbrev tupleSize : USize := 32
abbrev listSize : USize := 40
abbrev dictSize : USize := 48
abbrev setSize : USize := 200
abbrev sliceSize : USize := 40
abbrev methSize : USize := 48
abbrev cfuncSize : USize := 56
abbrev cellSize : USize := 24
abbrev excSize : USize := 72
abbrev excGroupSize : USize := 88
abbrev excSyntaxSize : USize := 136
abbrev excImportSize : USize := 104
abbrev excUnicodeSize : USize := 112
abbrev excExitSize : USize := 80
abbrev excOSSize : USize := 112
abbrev excStopSize : USize := 80
abbrev excNameSize : USize := 80
abbrev excAttrSize : USize := 88
abbrev mdefSize : USize := 104
abbrev mlSize : USize := 32
abbrev tsSize : USize := 288
abbrev errStackSize : USize := 16
abbrev parserSize : USize := 72
abbrev bufSize : USize := 80

/-- Static types. -/
def typeSymbols : Array String := #[
  "PyAsyncGen_Type", "PyBaseObject_Type", "PyBool_Type", "PyByteArrayIter_Type", "PyByteArray_Type", "PyBytesIter_Type", "PyBytes_Type", "PyCFunction_Type",
  "PyCMethod_Type", "PyCallIter_Type", "PyCapsule_Type", "PyCell_Type", "PyClassMethodDescr_Type", "PyClassMethod_Type", "PyCode_Type", "PyComplex_Type",
  "PyContextToken_Type", "PyContextVar_Type", "PyContext_Type", "PyCoro_Type", "PyDictItems_Type", "PyDictIterItem_Type", "PyDictIterKey_Type",
  "PyDictIterValue_Type", "PyDictKeys_Type", "PyDictProxy_Type", "PyDictRevIterItem_Type", "PyDictRevIterKey_Type", "PyDictRevIterValue_Type",
  "PyDictValues_Type", "PyDict_Type", "PyEllipsis_Type", "PyEnum_Type", "PyFilter_Type", "PyFloat_Type", "PyFrame_Type", "PyFrozenSet_Type",
  "PyFunction_Type", "PyGen_Type", "PyGetSetDescr_Type", "PyInstanceMethod_Type", "PyListIter_Type", "PyListRevIter_Type", "PyList_Type", "PyLongRangeIter_Type",
  "PyLong_Type", "PyMap_Type", "PyMemberDescr_Type", "PyMemoryView_Type", "PyMethodDescr_Type", "PyMethod_Type", "PyModuleDef_Type", "PyModule_Type",
  "PyODictItems_Type", "PyODictIter_Type", "PyODictKeys_Type", "PyODictValues_Type", "PyODict_Type", "PyPickleBuffer_Type", "PyProperty_Type",
  "PyRangeIter_Type", "PyRange_Type", "PyReversed_Type", "PySeqIter_Type", "PySetIter_Type", "PySet_Type", "PySlice_Type", "PyStaticMethod_Type",
  "PyStdPrinter_Type", "PySuper_Type", "PyTraceBack_Type", "PyTupleIter_Type", "PyTuple_Type", "PyType_Type", "PyUnicodeIter_Type", "PyUnicode_Type",
  "PyWrapperDescr_Type", "PyZip_Type", "Py_GenericAliasType", "_PyAsyncGenASend_Type", "_PyAsyncGenAThrow_Type", "_PyAsyncGenWrappedValue_Type",
  "_PyCoroWrapper_Type", "_PyInterpreterID_Type", "_PyManagedBuffer_Type", "_PyMethodWrapper_Type", "_PyNone_Type", "_PyNotImplemented_Type",
  "_PyWeakref_CallableProxyType", "_PyWeakref_ProxyType", "_PyWeakref_RefType"]
/-- Variables that point to the exception classes. -/
def excSymbols : Array String := #[
  "PyExc_ArithmeticError", "PyExc_AssertionError", "PyExc_AttributeError", "PyExc_BaseException", "PyExc_BaseExceptionGroup", "PyExc_BlockingIOError",
  "PyExc_BrokenPipeError", "PyExc_BufferError", "PyExc_BytesWarning", "PyExc_ChildProcessError", "PyExc_ConnectionAbortedError", "PyExc_ConnectionError",
  "PyExc_ConnectionRefusedError", "PyExc_ConnectionResetError", "PyExc_DeprecationWarning", "PyExc_EOFError", "PyExc_EncodingWarning", "PyExc_EnvironmentError",
  "PyExc_Exception", "PyExc_FileExistsError", "PyExc_FileNotFoundError", "PyExc_FloatingPointError", "PyExc_FutureWarning", "PyExc_GeneratorExit",
  "PyExc_IOError", "PyExc_ImportError", "PyExc_ImportWarning", "PyExc_IndentationError", "PyExc_IndexError", "PyExc_InterruptedError", "PyExc_IsADirectoryError",
  "PyExc_KeyError", "PyExc_KeyboardInterrupt", "PyExc_LookupError", "PyExc_MemoryError", "PyExc_ModuleNotFoundError", "PyExc_NameError", "PyExc_NotADirectoryError",
  "PyExc_NotImplementedError", "PyExc_OSError", "PyExc_OverflowError", "PyExc_PendingDeprecationWarning", "PyExc_PermissionError", "PyExc_ProcessLookupError",
  "PyExc_RecursionError", "PyExc_ReferenceError", "PyExc_ResourceWarning", "PyExc_RuntimeError", "PyExc_RuntimeWarning", "PyExc_StopAsyncIteration",
  "PyExc_StopIteration", "PyExc_SyntaxError", "PyExc_SyntaxWarning", "PyExc_SystemError", "PyExc_SystemExit", "PyExc_TabError", "PyExc_TimeoutError",
  "PyExc_TypeError", "PyExc_UnboundLocalError", "PyExc_UnicodeDecodeError", "PyExc_UnicodeEncodeError", "PyExc_UnicodeError", "PyExc_UnicodeTranslateError",
  "PyExc_UnicodeWarning", "PyExc_UserWarning", "PyExc_ValueError", "PyExc_Warning", "PyExc_ZeroDivisionError"]

-- Room for a prefix stands before every object.
@[extern c inline "({\n%:ifdef __APPLE__\n__asm__(\".ifndef _PyAsyncGen_Type\\n.pushsection __DATA,__data\\n.p2align 4\\n.globl _PyLean_data\\n_PyLean_data:\\n.irp s,PyAsyncGen_Type,PyBaseObject_Type,PyBool_Type,PyByteArrayIter_Type,PyByteArray_Type,PyBytesIter_Type,PyBytes_Type,PyCFunction_Type,PyCMethod_Type,PyCallIter_Type,PyCapsule_Type,PyCell_Type,PyClassMethodDescr_Type,PyClassMethod_Type,PyCode_Type,PyComplex_Type,PyContextToken_Type,PyContextVar_Type,PyContext_Type,PyCoro_Type,PyDictItems_Type,PyDictIterItem_Type,PyDictIterKey_Type,PyDictIterValue_Type,PyDictKeys_Type,PyDictProxy_Type,PyDictRevIterItem_Type,PyDictRevIterKey_Type,PyDictRevIterValue_Type,PyDictValues_Type,PyDict_Type,PyEllipsis_Type,PyEnum_Type,PyFilter_Type,PyFloat_Type,PyFrame_Type,PyFrozenSet_Type,PyFunction_Type,PyGen_Type,PyGetSetDescr_Type,PyInstanceMethod_Type,PyListIter_Type,PyListRevIter_Type,PyList_Type,PyLongRangeIter_Type,PyLong_Type,PyMap_Type,PyMemberDescr_Type,PyMemoryView_Type,PyMethodDescr_Type,PyMethod_Type,PyModuleDef_Type,PyModule_Type,PyODictItems_Type,PyODictIter_Type,PyODictKeys_Type,PyODictValues_Type,PyODict_Type,PyPickleBuffer_Type,PyProperty_Type,PyRangeIter_Type,PyRange_Type,PyReversed_Type,PySeqIter_Type,PySetIter_Type,PySet_Type,PySlice_Type,PyStaticMethod_Type,PyStdPrinter_Type,PySuper_Type,PyTraceBack_Type,PyTupleIter_Type,PyTuple_Type,PyType_Type,PyUnicodeIter_Type,PyUnicode_Type,PyWrapperDescr_Type,PyZip_Type,Py_GenericAliasType,_PyAsyncGenASend_Type,_PyAsyncGenAThrow_Type,_PyAsyncGenWrappedValue_Type,_PyCoroWrapper_Type,_PyInterpreterID_Type,_PyManagedBuffer_Type,_PyMethodWrapper_Type,_PyNone_Type,_PyNotImplemented_Type,_PyWeakref_CallableProxyType,_PyWeakref_ProxyType,_PyWeakref_RefType\\n.p2align 4\\n.space 48\\n.globl _\\\\s\\n.alt_entry _\\\\s\\n_\\\\s:\\n.space 416\\n.endr\\n.irp s,PyExc_ArithmeticError,PyExc_AssertionError,PyExc_AttributeError,PyExc_BaseException,PyExc_BaseExceptionGroup,PyExc_BlockingIOError,PyExc_BrokenPipeError,PyExc_BufferError,PyExc_BytesWarning,PyExc_ChildProcessError,PyExc_ConnectionAbortedError,PyExc_ConnectionError,PyExc_ConnectionRefusedError,PyExc_ConnectionResetError,PyExc_DeprecationWarning,PyExc_EOFError,PyExc_EncodingWarning,PyExc_EnvironmentError,PyExc_Exception,PyExc_FileExistsError,PyExc_FileNotFoundError,PyExc_FloatingPointError,PyExc_FutureWarning,PyExc_GeneratorExit,PyExc_IOError,PyExc_ImportError,PyExc_ImportWarning,PyExc_IndentationError,PyExc_IndexError,PyExc_InterruptedError,PyExc_IsADirectoryError,PyExc_KeyError,PyExc_KeyboardInterrupt,PyExc_LookupError,PyExc_MemoryError,PyExc_ModuleNotFoundError,PyExc_NameError,PyExc_NotADirectoryError,PyExc_NotImplementedError,PyExc_OSError,PyExc_OverflowError,PyExc_PendingDeprecationWarning,PyExc_PermissionError,PyExc_ProcessLookupError,PyExc_RecursionError,PyExc_ReferenceError,PyExc_ResourceWarning,PyExc_RuntimeError,PyExc_RuntimeWarning,PyExc_StopAsyncIteration,PyExc_StopIteration,PyExc_SyntaxError,PyExc_SyntaxWarning,PyExc_SystemError,PyExc_SystemExit,PyExc_TabError,PyExc_TimeoutError,PyExc_TypeError,PyExc_UnboundLocalError,PyExc_UnicodeDecodeError,PyExc_UnicodeEncodeError,PyExc_UnicodeError,PyExc_UnicodeTranslateError,PyExc_UnicodeWarning,PyExc_UserWarning,PyExc_ValueError,PyExc_Warning,PyExc_ZeroDivisionError\\n.p2align 3\\n.globl _\\\\s\\n.alt_entry _\\\\s\\n_\\\\s:\\n.space 8\\n.endr\\n.irp s,_Py_NoneStruct,_Py_EllipsisObject,_Py_NotImplementedStruct\\n.p2align 4\\n.space 48\\n.globl _\\\\s\\n.alt_entry _\\\\s\\n_\\\\s:\\n.space 16\\n.endr\\n.irp s,_Py_TrueStruct,_Py_FalseStruct\\n.p2align 4\\n.space 48\\n.globl _\\\\s\\n.alt_entry _\\\\s\\n_\\\\s:\\n.space 32\\n.endr\\n.irp s,_PyLean_ints\\n.p2align 4\\n.globl _\\\\s\\n.alt_entry _\\\\s\\n_\\\\s:\\n.space 20960\\n.endr\\n.irp s,Py_BytesWarningFlag,Py_DebugFlag,Py_DontWriteBytecodeFlag,Py_FrozenFlag,Py_HasFileSystemDefaultEncoding,Py_HashRandomizationFlag,Py_IgnoreEnvironmentFlag,Py_InspectFlag,Py_InteractiveFlag,Py_IsolatedFlag,Py_NoSiteFlag,Py_NoUserSiteDirectory,Py_OptimizeFlag,Py_QuietFlag,Py_UTF8Mode,Py_UnbufferedStdioFlag,Py_VerboseFlag,_Py_HashSecret_Initialized\\n.p2align 2\\n.globl _\\\\s\\n.alt_entry _\\\\s\\n_\\\\s:\\n.space 4\\n.endr\\n.irp s,PyStructSequence_UnnamedField,Py_FileSystemDefaultEncodeErrors,Py_FileSystemDefaultEncoding,Py_hexdigits,PyImport_FrozenModules,Py_Version,PyImport_Inittab,PyOS_InputHook,PyOS_ReadlineFunctionPointer,_PyOS_ReadlineTState\\n.p2align 3\\n.globl _\\\\s\\n.alt_entry _\\\\s\\n_\\\\s:\\n.space 8\\n.endr\\n.irp s,_Py_ctype_table\\n.p2align 4\\n.globl _\\\\s\\n.alt_entry _\\\\s\\n_\\\\s:\\n.space 1024\\n.endr\\n.irp s,_Py_ctype_tolower,_Py_ctype_toupper\\n.p2align 4\\n.globl _\\\\s\\n.alt_entry _\\\\s\\n_\\\\s:\\n.space 256\\n.endr\\n.irp s,_Py_SwappedOp,_Py_HashSecret\\n.p2align 3\\n.globl _\\\\s\\n.alt_entry _\\\\s\\n_\\\\s:\\n.space 24\\n.endr\\n.irp s,_Py_ascii_whitespace\\n.p2align 4\\n.globl _\\\\s\\n.alt_entry _\\\\s\\n_\\\\s:\\n.space 128\\n.endr\\n.irp s,_PyByteArray_empty_string\\n.p2align 3\\n.globl _\\\\s\\n.alt_entry _\\\\s\\n_\\\\s:\\n.space 8\\n.endr\\n.popsection\\n.endif\\n\");\n%:else\n__asm__(\".pushsection .bss\\n.ifndef PyAsyncGen_Type\\n.irp s,PyAsyncGen_Type,PyBaseObject_Type,PyBool_Type,PyByteArrayIter_Type,PyByteArray_Type,PyBytesIter_Type,PyBytes_Type,PyCFunction_Type,PyCMethod_Type,PyCallIter_Type,PyCapsule_Type,PyCell_Type,PyClassMethodDescr_Type,PyClassMethod_Type,PyCode_Type,PyComplex_Type,PyContextToken_Type,PyContextVar_Type,PyContext_Type,PyCoro_Type,PyDictItems_Type,PyDictIterItem_Type,PyDictIterKey_Type,PyDictIterValue_Type,PyDictKeys_Type,PyDictProxy_Type,PyDictRevIterItem_Type,PyDictRevIterKey_Type,PyDictRevIterValue_Type,PyDictValues_Type,PyDict_Type,PyEllipsis_Type,PyEnum_Type,PyFilter_Type,PyFloat_Type,PyFrame_Type,PyFrozenSet_Type,PyFunction_Type,PyGen_Type,PyGetSetDescr_Type,PyInstanceMethod_Type,PyListIter_Type,PyListRevIter_Type,PyList_Type,PyLongRangeIter_Type,PyLong_Type,PyMap_Type,PyMemberDescr_Type,PyMemoryView_Type,PyMethodDescr_Type,PyMethod_Type,PyModuleDef_Type,PyModule_Type,PyODictItems_Type,PyODictIter_Type,PyODictKeys_Type,PyODictValues_Type,PyODict_Type,PyPickleBuffer_Type,PyProperty_Type,PyRangeIter_Type,PyRange_Type,PyReversed_Type,PySeqIter_Type,PySetIter_Type,PySet_Type,PySlice_Type,PyStaticMethod_Type,PyStdPrinter_Type,PySuper_Type,PyTraceBack_Type,PyTupleIter_Type,PyTuple_Type,PyType_Type,PyUnicodeIter_Type,PyUnicode_Type,PyWrapperDescr_Type,PyZip_Type,Py_GenericAliasType,_PyAsyncGenASend_Type,_PyAsyncGenAThrow_Type,_PyAsyncGenWrappedValue_Type,_PyCoroWrapper_Type,_PyInterpreterID_Type,_PyManagedBuffer_Type,_PyMethodWrapper_Type,_PyNone_Type,_PyNotImplemented_Type,_PyWeakref_CallableProxyType,_PyWeakref_ProxyType,_PyWeakref_RefType\\n.balign 16\\n.skip 48\\n.globl \\\\s\\n.type \\\\s, @object\\n.size \\\\s, 416\\n\\\\s: .skip 416\\n.endr\\n.irp s,PyExc_ArithmeticError,PyExc_AssertionError,PyExc_AttributeError,PyExc_BaseException,PyExc_BaseExceptionGroup,PyExc_BlockingIOError,PyExc_BrokenPipeError,PyExc_BufferError,PyExc_BytesWarning,PyExc_ChildProcessError,PyExc_ConnectionAbortedError,PyExc_ConnectionError,PyExc_ConnectionRefusedError,PyExc_ConnectionResetError,PyExc_DeprecationWarning,PyExc_EOFError,PyExc_EncodingWarning,PyExc_EnvironmentError,PyExc_Exception,PyExc_FileExistsError,PyExc_FileNotFoundError,PyExc_FloatingPointError,PyExc_FutureWarning,PyExc_GeneratorExit,PyExc_IOError,PyExc_ImportError,PyExc_ImportWarning,PyExc_IndentationError,PyExc_IndexError,PyExc_InterruptedError,PyExc_IsADirectoryError,PyExc_KeyError,PyExc_KeyboardInterrupt,PyExc_LookupError,PyExc_MemoryError,PyExc_ModuleNotFoundError,PyExc_NameError,PyExc_NotADirectoryError,PyExc_NotImplementedError,PyExc_OSError,PyExc_OverflowError,PyExc_PendingDeprecationWarning,PyExc_PermissionError,PyExc_ProcessLookupError,PyExc_RecursionError,PyExc_ReferenceError,PyExc_ResourceWarning,PyExc_RuntimeError,PyExc_RuntimeWarning,PyExc_StopAsyncIteration,PyExc_StopIteration,PyExc_SyntaxError,PyExc_SyntaxWarning,PyExc_SystemError,PyExc_SystemExit,PyExc_TabError,PyExc_TimeoutError,PyExc_TypeError,PyExc_UnboundLocalError,PyExc_UnicodeDecodeError,PyExc_UnicodeEncodeError,PyExc_UnicodeError,PyExc_UnicodeTranslateError,PyExc_UnicodeWarning,PyExc_UserWarning,PyExc_ValueError,PyExc_Warning,PyExc_ZeroDivisionError\\n.balign 8\\n.skip 0\\n.globl \\\\s\\n.type \\\\s, @object\\n.size \\\\s, 8\\n\\\\s: .skip 8\\n.endr\\n.irp s,_Py_NoneStruct,_Py_EllipsisObject,_Py_NotImplementedStruct\\n.balign 16\\n.skip 48\\n.globl \\\\s\\n.type \\\\s, @object\\n.size \\\\s, 16\\n\\\\s: .skip 16\\n.endr\\n.irp s,_Py_TrueStruct,_Py_FalseStruct\\n.balign 16\\n.skip 48\\n.globl \\\\s\\n.type \\\\s, @object\\n.size \\\\s, 32\\n\\\\s: .skip 32\\n.endr\\n.irp s,_PyLean_ints\\n.balign 16\\n.skip 0\\n.globl \\\\s\\n.type \\\\s, @object\\n.size \\\\s, 20960\\n\\\\s: .skip 20960\\n.endr\\n.irp s,Py_BytesWarningFlag,Py_DebugFlag,Py_DontWriteBytecodeFlag,Py_FrozenFlag,Py_HasFileSystemDefaultEncoding,Py_HashRandomizationFlag,Py_IgnoreEnvironmentFlag,Py_InspectFlag,Py_InteractiveFlag,Py_IsolatedFlag,Py_NoSiteFlag,Py_NoUserSiteDirectory,Py_OptimizeFlag,Py_QuietFlag,Py_UTF8Mode,Py_UnbufferedStdioFlag,Py_VerboseFlag,_Py_HashSecret_Initialized\\n.balign 4\\n.skip 0\\n.globl \\\\s\\n.type \\\\s, @object\\n.size \\\\s, 4\\n\\\\s: .skip 4\\n.endr\\n.irp s,PyStructSequence_UnnamedField,Py_FileSystemDefaultEncodeErrors,Py_FileSystemDefaultEncoding,Py_hexdigits,PyImport_FrozenModules,Py_Version,PyImport_Inittab,PyOS_InputHook,PyOS_ReadlineFunctionPointer,_PyOS_ReadlineTState\\n.balign 8\\n.skip 0\\n.globl \\\\s\\n.type \\\\s, @object\\n.size \\\\s, 8\\n\\\\s: .skip 8\\n.endr\\n.irp s,_Py_ctype_table\\n.balign 16\\n.skip 0\\n.globl \\\\s\\n.type \\\\s, @object\\n.size \\\\s, 1024\\n\\\\s: .skip 1024\\n.endr\\n.irp s,_Py_ctype_tolower,_Py_ctype_toupper\\n.balign 16\\n.skip 0\\n.globl \\\\s\\n.type \\\\s, @object\\n.size \\\\s, 256\\n\\\\s: .skip 256\\n.endr\\n.irp s,_Py_SwappedOp,_Py_HashSecret\\n.balign 8\\n.skip 0\\n.globl \\\\s\\n.type \\\\s, @object\\n.size \\\\s, 24\\n\\\\s: .skip 24\\n.endr\\n.irp s,_Py_ascii_whitespace\\n.balign 16\\n.skip 0\\n.globl \\\\s\\n.type \\\\s, @object\\n.size \\\\s, 128\\n\\\\s: .skip 128\\n.endr\\n.irp s,_PyByteArray_empty_string\\n.balign 8\\n.skip 0\\n.globl \\\\s\\n.type \\\\s, @object\\n.size \\\\s, 8\\n\\\\s: .skip 8\\n.endr\\n.endif\\n.popsection\\n\");\n%:endif\nlean_box(0); })"]
private opaque defineData (u : Unit) : BaseIO Unit
@[noinline] private def initData : BaseIO Unit := defineData ()
initialize initData

end LeanPython.VM.Capi
