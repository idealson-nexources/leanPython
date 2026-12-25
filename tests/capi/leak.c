/* A container that holds something, made, filled and given up in all the ways there are, by C and by Python: test_leak.py counts what stays in memory. */
#include <Python.h>
#ifdef __APPLE__
#include <mach/mach.h>
#include <malloc/malloc.h>
#else
#include <malloc.h>
#endif

static PyObject *noop(PyObject *self, PyObject *a) { Py_RETURN_NONE; }
static PyMethodDef noop_def = {"noop", noop, METH_O};
/* What is put into a container; `cls` has instances with attributes. */
static PyObject *content(int k, PyObject *cls) {
  PyObject *x = PyLong_FromLong(100000), *v = NULL, *t;
  switch (k) {
  case 0: v = PyList_New(1); PyList_SET_ITEM(v, 0, Py_NewRef(x)); break;
  case 1: v = PyList_New(0); break;
  case 2: v = PyDict_New(); PyDict_SetItemString(v, "a", x); break;
  case 3: v = PySet_New(NULL); PySet_Add(v, x); break;
  case 4: v = PyByteArray_FromStringAndSize("0123456789", 10); break;
  case 5: v = PyBytes_FromStringAndSize("0123456789", 10); break;
  case 6: v = PyUnicode_FromFormat("text %d", 100000); break;
  case 7: v = PyTuple_Pack(1, x); break;
  case 8: v = PyObject_CallNoArgs(cls); if (v) PyObject_SetAttrString(v, "a", x); break;
  case 9: v = PyCFunction_New(&noop_def, x); break;
  case 10: v = Py_NewRef(cls); break;
  case 11: t = PyList_New(0); v = PyObject_GetIter(t); Py_DECREF(t); break;
  case 12: t = PyBytes_FromString("0123456789"); v = PyMemoryView_FromObject(t); Py_DECREF(t); break;
  case 13: v = PyFloat_FromDouble(1.5); break;
  case 14: v = PyLong_FromUnsignedLongLong(12345678901234567890ULL); break;
  case 15: v = PyUnicode_New(12, 127); memcpy(PyUnicode_1BYTE_DATA(v), "written here", 12); break;
  }
  Py_DECREF(x);
  return v;
}
static PyObject *make(PyObject *self, PyObject *a) {
  int k; PyObject *cls;
  if (!PyArg_ParseTuple(a, "iO", &k, &cls)) return NULL;
  return content(k, cls);
}
/* Put `v` into the container `c`, which it has under the name or the key "t". */
static int put(PyObject *c, PyObject *v) {
  if (PyDict_Check(c)) return PyDict_SetItemString(c, "t", v);
  if (PyList_Check(c)) return PyList_Append(c, v);
  if (PyAnySet_Check(c)) return PySet_Add(c, v);
  if (PyCell_Check(c)) return PyCell_Set(c, v);
  if (PyExceptionInstance_Check(c)) {
    PyObject *t = PyTuple_Pack(1, v);
    int r = PyObject_SetAttrString(c, "args", t);
    Py_DECREF(t);
    return r;
  }
  if (PyObject_HasAttrString(c, "append")) {
    PyObject *r = PyObject_CallMethod(c, "append", "O", v);
    Py_XDECREF(r);
    return r ? 0 : -1;
  }
  return PyObject_SetAttrString(c, "t", v);
}
/* What orjson does once a dict has its own reference: the count goes down, and nobody looks if it was the last one. */
static void less(PyObject *o) { if (!_Py_IsImmortal(o)) o->ob_refcnt--; }
extern int _PyDict_SetItem_KnownHash(PyObject *, PyObject *, PyObject *, Py_hash_t);
/* The container of kind `k`, with `v` in it; `arg` is a class or a type, when it needs one. */
static PyObject *box(int k, PyObject *arg, PyObject *v) {
  PyObject *o = NULL, *t;
  switch (k) {
  case 0: o = PyDict_New(); PyDict_SetItemString(o, "t", v); return o;
  case 1: o = PyDict_New(); t = PyUnicode_FromString("t"); PyDict_SetItem(o, t, v); Py_DECREF(t); return o;
  case 2: o = PyList_New(1); PyList_SET_ITEM(o, 0, Py_NewRef(v)); return o;
  case 3: o = PyList_New(0); PyList_Append(o, v); return o;
  case 4: o = PyTuple_New(1); PyTuple_SET_ITEM(o, 0, Py_NewRef(v)); return o;
  case 5: o = PySet_New(NULL); if (PySet_Add(o, v)) PyErr_Clear(); return o;
  case 6: o = PyFrozenSet_New(NULL); if (PySet_Add(o, v)) PyErr_Clear(); return o;
  case 7: o = PyObject_CallNoArgs(arg); if (o) PyObject_SetAttrString(o, "t", v); return o;
  case 8: PyObject_SetAttrString(arg, "t", v); return Py_NewRef(arg);
  case 9: o = PyModule_New("box"); PyModule_AddObjectRef(o, "t", v); return o;
  case 10: return PyCell_New(v);
  case 11: return PyObject_CallFunctionObjArgs(PyExc_ValueError, v, NULL);
  case 12: t = PyDict_New(); PyDict_SetItemString(t, "t", v); o = PyDictProxy_New(t); Py_DECREF(t); return o;
  case 13: o = PyObject_CallNoArgs(arg); if (o) Py_XDECREF(PyObject_CallMethod(o, "append", "O", v)); return o;
  case 14:
    o = PyDict_New();
    t = PyUnicode_FromString("a long key that orjson does not keep for the next time, as it does with short ones");
    _PyDict_SetItem_KnownHash(o, t, v, PyObject_Hash(t));
    less(t);
    return o;
  }
  return o;
}
static PyObject *boxed(PyObject *self, PyObject *a) {
  int k; PyObject *arg, *v;
  if (!PyArg_ParseTuple(a, "iOO", &k, &arg, &v)) return NULL;
  return box(k, arg, v);
}
/* All of it in C: with `keep` the container is given to Python, or it ends here. */
static PyObject *both(PyObject *self, PyObject *a) {
  int k, c, keep; PyObject *arg, *cls;
  if (!PyArg_ParseTuple(a, "iOiOi", &k, &arg, &c, &cls, &keep)) return NULL;
  PyObject *v = content(c, cls);
  if (!v) return NULL;
  PyObject *o = box(k, arg, v);
  if (k == 14) less(v); else Py_DECREF(v);
  if (!o || keep) return o;
  Py_DECREF(o);
  Py_RETURN_NONE;
}
static PyObject *store(PyObject *self, PyObject *a) {
  PyObject *c, *v;
  if (!PyArg_ParseTuple(a, "OO", &c, &v)) return NULL;
  if (put(c, v)) { if (!PyErr_ExceptionMatches(PyExc_TypeError)) return NULL; PyErr_Clear(); }
  Py_RETURN_NONE;
}
/* The last reference is given up by C: `l` holds the object. */
static PyObject *drop(PyObject *self, PyObject *l) {
  PyObject *o = Py_NewRef(PyList_GET_ITEM(l, 0));
  PyList_SetSlice(l, 0, 1, NULL);
  Py_DECREF(o);
  Py_RETURN_NONE;
}
#ifdef __APPLE__
static kern_return_t at(task_t t, vm_address_t a, vm_size_t n, void **p) { *p = (void *)a; return KERN_SUCCESS; }
static void add(task_t t, void *sum, unsigned kind, vm_range_t *r, unsigned n) { for (unsigned i = 0; i < n; i++) if (r[i].size < 32768) *(size_t *)sum += r[i].size; }
#endif
/* Bytes that malloc() has given and that nobody has given back. */
static PyObject *used(PyObject *self, PyObject *a) {
#ifdef __APPLE__
  /* Its statistics still count big blocks that were just freed, such as the tables of a collection: the small blocks in use are added up. */
  vm_address_t *zones; unsigned n; size_t sum = 0;
  if (malloc_get_all_zones(mach_task_self(), at, &zones, &n) != KERN_SUCCESS) { PyErr_SetString(PyExc_OSError, "no zones"); return NULL; }
  for (unsigned i = 0; i < n; i++) { malloc_zone_t *z = (malloc_zone_t *)zones[i];
    if (z->introspect && z->introspect->enumerator) z->introspect->enumerator(mach_task_self(), &sum, MALLOC_PTR_IN_USE_RANGE_TYPE, zones[i], at, add); }
  return PyLong_FromSize_t(sum);
#else
  struct mallinfo2 m = mallinfo2();
  return PyLong_FromSize_t(m.uordblks + m.hblkhd);
#endif
}
/* A block that is lost, to see that the test sees it. */
static PyObject *lose(PyObject *self, PyObject *a) { if (!malloc(24)) return PyErr_NoMemory(); Py_RETURN_NONE; }
static PyMethodDef defs[] = {{"make", make, METH_VARARGS}, {"boxed", boxed, METH_VARARGS}, {"both", both, METH_VARARGS}, {"store", store, METH_VARARGS},
                             {"drop", drop, METH_O}, {"used", used, METH_NOARGS}, {"lose", lose, METH_NOARGS}, {0}};
static struct PyModuleDef def = {PyModuleDef_HEAD_INIT, "leak", 0, -1, defs};
PyMODINIT_FUNC PyInit_leak(void) { return PyModule_Create(&def); }
