# `__buffer__` and `__release_buffer__` of the classes that have a buffer
import array, collections.abc, ctypes, io, mmap, pickle
def T(f):
    try: return f()
    except Exception as e: return type(e).__name__, str(e)
class A(array.array):
    def __buffer__(self, flags): return super().__buffer__(flags)
for o in bytearray(b"abcd"), array.array("h", [1, 2]), A("b", b"xy"), mmap.mmap(-1, 9), memoryview(b"a"), io.BytesIO(b"abc").getbuffer().obj, pickle.PickleBuffer(b"ab"), (ctypes.c_char * 3)(), ctypes.c_int(5), b"a", "a":
    t = type(o); print(t.__name__, hasattr(t, "__buffer__"), hasattr(t, "__release_buffer__"), isinstance(o, collections.abc.Buffer))
    if not hasattr(t, "__buffer__"): continue
    m = o.__buffer__(284)
    print(bytes(m), m.format, m.readonly, T(lambda: bytes(o.__buffer__(285))), T(lambda: o.__buffer__("x")), T(lambda: o.__buffer__(1 << 40)))
    if hasattr(o, "close"): print(T(o.close))
    if hasattr(t, "__release_buffer__") and t is not memoryview:
        for x in 3, memoryview(b"q"), m, m: print(T(lambda: o.__release_buffer__(x)))
    if hasattr(o, "close"): print(T(o.close))
