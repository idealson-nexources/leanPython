"""Writes LeanPython/VM/Capi/Data.lean: offsets of the fields of CPython's structures and storage of the data symbols of its C API.

usage: capi_data.py <CPython's Include> <directory of pyconfig.h> > LeanPython/VM/Capi/Data.lean
The numbers come from the C compiler, given CPython's own headers."""
import glob
import re
import subprocess
import sys
import tempfile

inc = sys.argv[1:]
headers = "\n".join(open(f).read() for f in glob.glob(inc[0] + "/*.h") + glob.glob(inc[0] + "/cpython/*.h"))
types = sorted(set(re.findall(r"PyAPI_DATA\(PyTypeObject\)\s*(\w+)", headers)))
excs = sorted(set(re.findall(r"PyAPI_DATA\(PyObject \*\)\s*(PyExc_\w+)", headers)))
excs.remove("PyExc_WindowsError")  # Windows only

STRUCTS = {  # prefix of the Lean names: C type, fields
    "ty": ("PyTypeObject", "tp_name tp_basicsize tp_itemsize tp_dealloc tp_vectorcall_offset tp_getattr tp_setattr tp_as_async tp_repr tp_as_number "
           "tp_as_sequence tp_as_mapping tp_hash tp_call tp_str tp_getattro tp_setattro tp_as_buffer tp_flags tp_doc tp_traverse tp_clear "
           "tp_richcompare tp_weaklistoffset tp_iter tp_iternext tp_methods tp_members tp_getset tp_base tp_dict tp_descr_get tp_descr_set "
           "tp_dictoffset tp_init tp_alloc tp_new tp_free tp_is_gc tp_bases tp_mro tp_cache tp_subclasses tp_weaklist tp_del tp_version_tag "
           "tp_finalize tp_vectorcall"),
    "ht": ("PyHeapTypeObject", "as_async as_number as_mapping as_sequence as_buffer ht_name ht_slots ht_qualname ht_cached_keys ht_module _ht_tpname"),
    "var": ("PyVarObject", "ob_size"),
    "long": ("PyLongObject", "long_value.lv_tag long_value.ob_digit"),
    "float": ("PyFloatObject", "ob_fval"),
    "complex": ("PyComplexObject", "cval"),
    "bytes": ("PyBytesObject", "ob_shash ob_sval"),
    "bytearray": ("PyByteArrayObject", "ob_alloc ob_bytes ob_start ob_exports"),
    "ascii": ("PyASCIIObject", "length hash state"),
    "compact": ("PyCompactUnicodeObject", "utf8_length utf8"),
    "uni": ("PyUnicodeObject", "data"),
    "tuple": ("PyTupleObject", "ob_item"),
    "list": ("PyListObject", "ob_item allocated"),
    "dict": ("PyDictObject", "ma_used ma_version_tag ma_keys ma_values"),
    "set": ("PySetObject", "fill used mask table hash finger smalltable weakreflist"),
    "slice": ("PySliceObject", "start stop step"),
    "meth": ("PyMethodObject", "im_func im_self im_weakreflist vectorcall"),
    "cfunc": ("PyCFunctionObject", "m_ml m_self m_module m_weakreflist vectorcall"),
    "cell": ("PyCellObject", "ob_ref"),
    "exc": ("PyBaseExceptionObject", "dict args notes traceback context cause suppress_context"),
    "excGroup": ("PyBaseExceptionGroupObject", "msg excs"),
    "excSyntax": ("PySyntaxErrorObject", "msg filename lineno offset end_lineno end_offset text print_file_and_line"),
    "excImport": ("PyImportErrorObject", "msg name path name_from"),
    "excUnicode": ("PyUnicodeErrorObject", "encoding object start end reason"),
    "excExit": ("PySystemExitObject", "code"),
    "excOS": ("PyOSErrorObject", "myerrno strerror filename filename2 written"),
    "excStop": ("PyStopIterationObject", "value"),
    "excName": ("PyNameErrorObject", "name"),
    "excAttr": ("PyAttributeErrorObject", "obj name"),
    "mdef": ("struct PyModuleDef", "m_base.m_init m_base.m_index m_base.m_copy m_name m_doc m_size m_methods m_slots m_traverse m_clear m_free"),
    "ml": ("PyMethodDef", "ml_name ml_meth ml_flags ml_doc"),
    "ts": ("PyThreadState", "prev next interp py_recursion_remaining py_recursion_limit c_recursion_remaining recursion_headroom tracing cframe "
           "c_profilefunc c_tracefunc current_exception exc_info dict gilstate_counter async_exc thread_id native_thread_id context datastack_chunk datastack_top id exc_state root_cframe"),
    "errStack": ("_PyErr_StackItem", "exc_value previous_item"),
    "parser": ("_PyArg_Parser", "initialized format keywords fname custom_msg pos min max kwtuple next"),
    "buf": ("Py_buffer", "buf obj len itemsize readonly ndim format shape strides suboffsets internal"),
}
c = '#include <stddef.h>\n#include <stdio.h>\n#include <Python.h>\n#include <frameobject.h>\nint main(void){\n'
for p, (t, fs) in STRUCTS.items():
    c += f'printf("{p}Size %zu\\n", sizeof({t}));\n'
    for f in fs.split():
        c += f'printf("{p}.{f.split(".")[-1]} %zu\\n", offsetof({t}, {f}));\n'
c += "}\n"
with tempfile.TemporaryDirectory() as d:
    open(d + "/a.c", "w").write(c)
    subprocess.run(["gcc", *("-I" + i for i in inc), d + "/a.c", "-o", d + "/a"], check=True)
    out = subprocess.run([d + "/a"], capture_output=True, text=True, check=True).stdout
# `_PyRuntime`, which code compiled with the internal headers reads (that of CPython's parser, for one): where its constant objects stand
RUNTIME = ("preinitialized core_initialized initialized interpreters.main main_thread preconfig parser.dummy_name static_objects.singletons.small_ints "
           "static_objects.singletons.bytes_empty static_objects.singletons.bytes_characters static_objects.singletons.strings.literals "
           "static_objects.singletons.strings.identifiers static_objects.singletons.strings.ascii static_objects.singletons.strings.latin1 "
           "static_objects.singletons.tuple_empty")
NAME = "v.Name.id v.Name.ctx lineno end_lineno"
core = '#define Py_BUILD_CORE 1\n#include <stddef.h>\n#include <stdio.h>\n#include <Python.h>\n#include "pycore_runtime.h"\n#include "pycore_interp.h"\nint main(void){\n'
core += 'printf("rtSize %zu\\n", sizeof(_PyRuntimeState));\nprintf("interpSize %zu\\n", sizeof(PyInterpreterState));\nprintf("rt.nameKind %d\\n", Name_kind);\n'
core += "".join(f'printf("rt.{f.split(".")[-1] if f != "interpreters.main" else "main"} %zu\\n", offsetof(_PyRuntimeState, {f}));\n' for f in RUNTIME.split())
core += "".join(f'printf("expr.{f.split(".")[-1]} %zu\\n", offsetof(struct _expr, {f}));\n' for f in NAME.split()) + "}\n"
with tempfile.TemporaryDirectory() as d:
    open(d + "/a.c", "w").write(core)
    subprocess.run(["gcc", *("-I" + i for i in inc), "-I" + inc[0] + "/internal", d + "/a.c", "-o", d + "/a"], check=True)
    out += subprocess.run([d + "/a"], capture_output=True, text=True, check=True).stdout
strings = open(inc[0] + "/internal/pycore_global_strings.h").read()
literals = re.findall(r'STRUCT_FOR_STR\(\w+, "(.*)"\)', strings)
identifiers = re.findall(r"^ +STRUCT_FOR_ID\((\w+)\)", strings, re.M)
# The locks inside have another size on each system, and move what follows them. Linux x86-64 and macOS ARM64; the system where this runs is measured again.
LOCKED = {"rt.preconfig": (3000, 2416), "rt.dummy_name": (1584, 1056), "rt.small_ints": (3112, 2528), "rt.bytes_empty": (11496, 10912),
          "rt.bytes_characters": (11536, 10952), "rt.literals": (23824, 23240), "rt.identifiers": (24960, 24376), "rt.ascii": (61248, 60664),
          "rt.latin1": (67392, 66808), "rt.tuple_empty": (75600, 75016), "rtSize": (459280, 458744), "interpSize": (383552, 383600)}
size = {}


def number(n):
    if n not in LOCKED:
        return size[n]
    if size[n] != LOCKED[n][sys.platform == "darwin"]:
        sys.exit(f"{n} is {size[n]} here: correct LOCKED")
    return "Ffi.plat {} {}".format(*LOCKED[n])


print('''/- Written by `tools/capi_data.py` from CPython 3.12's headers: do not edit.
Offsets of the fields of its structures, and storage of the data symbols of its C API (filled by `Capi/Core.lean`). -/
import LeanPython.VM.Ffi
set_option autoImplicit false

namespace LeanPython.VM.Capi

namespace Off''')
for l in out.splitlines():
    n, v = l.split()
    size[n] = int(v)
    if not n.endswith("Size"):
        print(f"abbrev {n} : USize := {number(n)}")
print("end Off")
for n, v in size.items():
    if n.endswith("Size"):
        print(f"abbrev {n} : USize := {number(n)}")


def arr(name, l):
    lines, line = [], "  "
    for x in l:
        if len(line) > 140:
            lines.append(line.rstrip())
            line = "  "
        line += f'"{x}", '
    print(f"def {name} : Array String := #[\n" + "\n".join(lines + [line.rstrip(", ")]) + "]")


print("\n/-- Static types. -/")
arr("typeSymbols", types)
print("/-- Variables that point to the exception classes. -/")
arr("excSymbols", excs)
print("/-- Texts of `_PyRuntime`, in the order where they stand there. -/")
arr("runtimeLiterals", literals)
arr("runtimeIds", identifiers)
PREFIX = 48
INTS = ("Py_BytesWarningFlag Py_DebugFlag Py_DontWriteBytecodeFlag Py_FrozenFlag Py_HasFileSystemDefaultEncoding Py_HashRandomizationFlag "
        "Py_IgnoreEnvironmentFlag Py_InspectFlag Py_InteractiveFlag Py_IsolatedFlag Py_NoSiteFlag Py_NoUserSiteDirectory Py_OptimizeFlag Py_QuietFlag "
        "Py_UTF8Mode Py_UnbufferedStdioFlag Py_VerboseFlag _Py_HashSecret_Initialized")
WORDS = ("PyStructSequence_UnnamedField Py_FileSystemDefaultEncodeErrors Py_FileSystemDefaultEncoding Py_hexdigits PyImport_FrozenModules Py_Version "
         "PyImport_Inittab PyOS_InputHook PyOS_ReadlineFunctionPointer _PyOS_ReadlineTState _PyLean_apart")
# names, bytes, bytes before, alignment
groups = [(types, size["tySize"], PREFIX, 16), (excs, 8, 0, 8),
          (["_Py_NoneStruct", "_Py_EllipsisObject", "_Py_NotImplementedStruct"], 16, PREFIX, 16), (["_Py_TrueStruct", "_Py_FalseStruct"], 32, PREFIX, 16),
          (["_PyLean_ints"], 262 * (32 + PREFIX), 0, 16), (INTS.split(), 4, 0, 4), (WORDS.split(), 8, 0, 8),
          (["_Py_ctype_table"], 1024, 0, 16), (["_Py_ctype_tolower", "_Py_ctype_toupper"], 256, 0, 16), (["_Py_SwappedOp", "_Py_HashSecret"], 24, 0, 8),
          (["_Py_ascii_whitespace"], 128, 0, 16), (["_PyByteArray_empty_string"], 8, 0, 8)]
asm = r".pushsection .bss\n.ifndef PyAsyncGen_Type\n"
for names, n, before, align in groups:
    asm += rf".irp s,{','.join(names)}\n.balign {align}\n.skip {before}\n.globl \\s\n.type \\s, @object\n.size \\s, {n}\n\\s: .skip {n}\n.endr\n"
asm += rf".balign 16\n.globl _PyRuntime\n.type _PyRuntime, @object\n.size _PyRuntime, {LOCKED['rtSize'][0]}\n_PyRuntime: .skip {LOCKED['rtSize'][0]}\n"
asm += r".endif\n.popsection\n"
# Mach-O: no sizes; `.alt_entry` keeps the symbols of one block together when the linker drops what nobody uses
mac = r".ifndef _PyAsyncGen_Type\n.pushsection __DATA,__data\n.p2align 4\n.globl _PyLean_data\n_PyLean_data:\n"
for names, n, before, align in groups:
    space = rf".space {before}\n" if before else ""
    mac += rf".irp s,{','.join(names)}\n.p2align {align.bit_length() - 1}\n{space}.globl _\\s\n.alt_entry _\\s\n_\\s:\n.space {n}\n.endr\n"
mac += rf".popsection\n.globl __PyRuntime\n.zerofill __DATA,__bss,__PyRuntime,{LOCKED['rtSize'][1]},4\n.endif\n"
print("\n-- Room for a prefix stands before every object.")
lean, mac = asm.replace("\\", "\\\\"), mac.replace("\\", "\\\\")
print(f'@[extern c inline "({{\\n%:ifdef __APPLE__\\n__asm__(\\"{mac}\\");\\n%:else\\n__asm__(\\"{lean}\\");\\n%:endif\\nlean_box(0); }})"]\n'
      "private opaque defineData (u : Unit) : BaseIO Unit")
print("@[noinline] private def initData : BaseIO Unit := defineData ()\ninitialize initData\n\nend LeanPython.VM.Capi")
