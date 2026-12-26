# C may keep the address of the bytes it was given, as long as they live
import ctypes
from ctypes import pythonapi as p
new = p.PyCapsule_New; new.restype = ctypes.py_object; new.argtypes = [ctypes.c_void_p, ctypes.c_char_p, ctypes.c_void_p]
name = p.PyCapsule_GetName; name.restype = ctypes.c_char_p; name.argtypes = [ctypes.py_object]
names = [b"module:%0*d" % (n, n) for n in range(1, 60)] + [b"libxml2:xmlDoc", b"destructor:xmlFreeDoc", b"\x00", b""] + [bytes(bytearray(b"z" * n)) for n in range(1, 200)]
caps = [new(1, n, None) for n in names]
other = [ctypes.create_string_buffer(b"-" * n) for n in range(1, 200)]
for n in range(2000): ctypes.CDLL(None).strlen(b"y" * (n % 300))
print(all(name(c) == n.split(b"\0")[0] for c, n in zip(caps, names)))
c = ctypes.c_char_p(names[3]); a = ctypes.cast(c, ctypes.c_void_p).value
print(a == ctypes.cast(names[3], ctypes.c_void_p).value, ctypes.string_at(a))

# a pointer is a sequence without an end
p = ctypes.cast((ctypes.c_int * 3)(5, 6, 7), ctypes.POINTER(ctypes.c_int))
it = iter(p)
print(type(it).__name__, next(it), next(it), 7 in p, hasattr(p, "__iter__"), [x for x, _ in zip(p, range(3))])
