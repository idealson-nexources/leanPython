# What a callback may do to the variables of its caller while nothing traces: `callback_spares` (docs/kernel.md) speaks of functions whose body the laws follow, and this one is not of them.
import ctypes, sys
def caller(f):
    n = 1
    f()
    return n
def quiet():
    return None
def writes():
    frame = sys._getframe(1)
    frame.f_locals["n"] = 2
def forces():
    frame = sys._getframe(1)
    frame.f_locals["n"] = 2
    ctypes.pythonapi.PyFrame_LocalsToFast(ctypes.py_object(frame), ctypes.c_int(0))
print(sys.gettrace(), caller(quiet), caller(writes), caller(forces))
