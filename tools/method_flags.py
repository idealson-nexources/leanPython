"""Write how CPython's C functions and methods take their arguments (`ml_flags`) to a table: the specialization of calls depends on it.

Usage: python3.12 tools/method_flags.py LeanPython/VM/Bytecode/method_flags.txt

One line per way: its letter, then the names. N `METH_NOARGS`, O `METH_O`, F `METH_FASTCALL`, K `METH_FASTCALL | METH_KEYWORDS`.
The others have no specialized instruction, and serve the C API: V `METH_VARARGS`, W `METH_VARARGS | METH_KEYWORDS`, M `METH_METHOD`, and small letters
for the methods of classes (`METH_CLASS`).
"""
import ctypes
import os
import sys
import tempfile
import types

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
target = sys.argv[1]
with tempfile.TemporaryDirectory() as d:
    sys.argv[1:] = [os.path.join(d, "docs.txt")]
    import docs  # collects the objects

WAYS = {0x4: "N", 0x8: "O", 0x80: "F", 0x82: "K", 0x1: "V", 0x3: "W", 0x282: "M"}
out = {w: set() for w in "NOFKVWM" + "nofkvwm"}
for key, obj in docs.objects.items():
    if type(obj) is types.BuiltinFunctionType:
        ml = ctypes.c_void_p.from_address(id(obj) + 16).value
    elif type(obj) in (types.MethodDescriptorType, types.ClassMethodDescriptorType):
        ml = ctypes.c_void_p.from_address(id(obj) + 40).value
    else:
        continue
    way = WAYS.get(ctypes.c_int.from_address(ml + 16).value & 0x28F)
    if type(obj) is types.ClassMethodDescriptorType:
        way = way.lower()
    if way:
        out[way].add(key)
with open(target, "w") as f:
    for w, keys in out.items():
        print(w, *sorted(keys), file=f)
