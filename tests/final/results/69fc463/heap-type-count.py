# The count of a class derived in Python from a heap type of C, by test_capi.test_misc (test_subclass_of_heap_gc_ctype_with_tpdealloc_decrefs_once).
import _testcapi, gc, sys, weakref
class T(_testcapi.HeapGcCType): pass
n = sys.getrefcount(T); x = T(); a = sys.getrefcount(T) - n; del x; b = sys.getrefcount(T) - n
for _ in range(100): T()
print("one instance:", a, "none:", b, "after 100 more:", sys.getrefcount(T) - n)
w = weakref.ref(T); del T; gc.collect(); print("the class goes:", w() is None)
