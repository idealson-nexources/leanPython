"""Write how CPython's C functions and methods take their arguments (`ml_flags`) to a table: the specialization of calls depends on it.

Usage: python3.12 tools/method_flags.py LeanPython/VM/Bytecode/method_flags.txt

One line per way: its letter, then the names. N `METH_NOARGS`, O `METH_O`, F `METH_FASTCALL`, K `METH_FASTCALL | METH_KEYWORDS`.
The others (`METH_VARARGS`, `METH_METHOD`) have no specialized instruction and are left out.
"""
import ctypes
import os
import sys
import types

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
target, sys.argv[1:] = sys.argv[1], [os.devnull]
import docs  # collects the objects

WAYS = {0x4: "N", 0x8: "O", 0x80: "F", 0x82: "K"}
out = {w: set() for w in "NOFK"}
for key, obj in docs.objects.items():
    if type(obj) is types.BuiltinFunctionType:
        ml = ctypes.c_void_p.from_address(id(obj) + 16).value
    elif type(obj) is types.MethodDescriptorType:
        ml = ctypes.c_void_p.from_address(id(obj) + 40).value
    else:
        continue
    way = WAYS.get(ctypes.c_int.from_address(ml + 16).value & 0x28F)
    if way:
        out[way].add(key)
with open(target, "w") as f:
    for w, keys in out.items():
        print(w, *sorted(keys), file=f)
