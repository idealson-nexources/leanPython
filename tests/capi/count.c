/* What sys.getrefcount and Py_REFCNT say of classes; Base is as _testcapi.HeapGcCType: tp_dealloc frees the object and gives the type back. */
#include <Python.h>
typedef struct { PyObject_HEAD int v; } O;
static int init(PyObject *s, PyObject *a, PyObject *k) { ((O *)s)->v = 10; return 0; }
static void dealloc(PyObject *s) { PyTypeObject *t = Py_TYPE(s); PyObject_GC_UnTrack(s); PyObject_GC_Del(s); Py_DECREF(t); }
static int trav(PyObject *s, visitproc visit, void *arg) { Py_VISIT(Py_TYPE(s)); return 0; }
static PyType_Slot sl[] = {{Py_tp_init, init}, {Py_tp_dealloc, dealloc}, {Py_tp_traverse, trav}, {0, 0}};
static PyType_Spec sp = {"count.Base", sizeof(O), 0, Py_TPFLAGS_DEFAULT | Py_TPFLAGS_BASETYPE | Py_TPFLAGS_HAVE_GC, sl};
static PyObject *refcnt(PyObject *m, PyObject *o) { return PyLong_FromSsize_t(Py_REFCNT(o)); }
static PyObject *hold(PyObject *m, PyObject *a) { PyObject *o; int n; if (!PyArg_ParseTuple(a, "Oi", &o, &n)) return NULL; while (n > 0) { Py_INCREF(o); n--; } while (n < 0) { Py_DECREF(o); n++; } Py_RETURN_NONE; }
static PyMethodDef d[] = {{"refcnt", refcnt, METH_O}, {"hold", hold, METH_VARARGS}, {0}};
static struct PyModuleDef md = {PyModuleDef_HEAD_INIT, "count", 0, -1, d};
PyMODINIT_FUNC PyInit_count(void) { PyObject *m = PyModule_Create(&md); PyModule_AddObject(m, "Base", PyType_FromSpec(&sp)); return m; }
