/* Py_TPFLAGS_METHOD_DESCRIPTOR: `o.f(x)` calls the object that the class has with `o` in front, and binds nothing. Three types of functions, which note what is asked of
   them: `Marked` has the flag, `Plain` has not, `Heap` has it and can be changed by a program. */
#include <Python.h>
#include <structmember.h>
#include <string.h>

typedef struct { PyObject_HEAD PyObject *name; vectorcallfunc vec; } Fn;
static long bound = 0;

static PyObject *run(PyObject *f, PyObject *const *a, size_t nf, PyObject *kw) {
  Py_ssize_t n = PyVectorcall_NARGS(nf);
  PyObject *t = PyTuple_New(n);
  if (!t) return NULL;
  for (Py_ssize_t i = 0; i < n; i++) PyTuple_SET_ITEM(t, i, Py_NewRef(a[i]));
  if (n == 2 && PyLong_Check(a[1]) && PyLong_AsLong(a[1]) == 13) { Py_DECREF(t); PyErr_SetString(PyExc_ValueError, "thirteen"); return NULL; }
  PyObject *r = Py_BuildValue("(ONO)", ((Fn *)f)->name, t, kw ? kw : Py_None);
  return r;
}
static PyObject *get(PyObject *f, PyObject *o, PyObject *c) {
  bound++;
  if (!o || o == Py_None) return Py_NewRef(f);
  return PyMethod_New(f, o);
}
static PyObject *make(PyTypeObject *t, PyObject *args, PyObject *kw) {
  PyObject *name;
  if (!PyArg_ParseTuple(args, "O", &name)) return NULL;
  Fn *f = (Fn *)t->tp_alloc(t, 0);
  if (!f) return NULL;
  f->name = Py_NewRef(name); f->vec = run;
  return (PyObject *)f;
}
static void gone(PyObject *f) { PyTypeObject *t = Py_TYPE(f); Py_XDECREF(((Fn *)f)->name); t->tp_free(f); if (t->tp_flags & Py_TPFLAGS_HEAPTYPE) Py_DECREF(t); }

#define FN(N, FLAG) static PyTypeObject N = { PyVarObject_HEAD_INIT(NULL, 0) .tp_name = "methdescr." #N, .tp_basicsize = sizeof(Fn), .tp_new = make, .tp_dealloc = gone, \
  .tp_descr_get = get, .tp_call = PyVectorcall_Call, .tp_vectorcall_offset = offsetof(Fn, vec), .tp_flags = Py_TPFLAGS_DEFAULT | Py_TPFLAGS_HAVE_VECTORCALL | FLAG };
FN(Marked, Py_TPFLAGS_METHOD_DESCRIPTOR)
FN(Plain, 0)
static PyMemberDef members[] = {{"__vectorcalloffset__", T_PYSSIZET, offsetof(Fn, vec), READONLY}, {NULL}};
static PyType_Slot slots[] = {{Py_tp_new, make}, {Py_tp_dealloc, gone}, {Py_tp_descr_get, get}, {Py_tp_call, PyVectorcall_Call}, {Py_tp_members, members}, {0, NULL}};
static PyType_Spec spec = {"methdescr.Heap", sizeof(Fn), 0, Py_TPFLAGS_DEFAULT | Py_TPFLAGS_HAVE_VECTORCALL | Py_TPFLAGS_METHOD_DESCRIPTOR, slots};

/* objects whose class is of C: without and with a __dict__ */
typedef struct { PyObject_HEAD PyObject *dict; } Obj;
static void ogone(PyObject *o) { Py_CLEAR(((Obj *)o)->dict); Py_TYPE(o)->tp_free(o); }
static PyTypeObject Bare = { PyVarObject_HEAD_INIT(NULL, 0) .tp_name = "methdescr.Bare", .tp_basicsize = sizeof(PyObject), .tp_new = PyType_GenericNew, .tp_flags = Py_TPFLAGS_DEFAULT | Py_TPFLAGS_BASETYPE };
static PyTypeObject Dicted = { PyVarObject_HEAD_INIT(NULL, 0) .tp_name = "methdescr.Dicted", .tp_basicsize = sizeof(Obj), .tp_new = PyType_GenericNew, .tp_dealloc = ogone, .tp_dictoffset = offsetof(Obj, dict),
  .tp_flags = Py_TPFLAGS_DEFAULT | Py_TPFLAGS_BASETYPE };

static PyObject *count(PyObject *m, PyObject *x) { long n = bound; bound = 0; return PyLong_FromLong(n); }
static PyObject *put(PyObject *m, PyObject *args) {
  PyObject *t, *n, *v;
  if (!PyArg_ParseTuple(args, "O!OO", &PyType_Type, &t, &n, &v)) return NULL;
  if (PyDict_SetItem(((PyTypeObject *)t)->tp_dict, n, v)) return NULL;
  PyType_Modified((PyTypeObject *)t);
  Py_RETURN_NONE;
}
static PyMethodDef methods[] = {{"count", count, METH_NOARGS}, {"put", put, METH_VARARGS}, {NULL}};
static struct PyModuleDef def = {PyModuleDef_HEAD_INIT, "methdescr", NULL, -1, methods};
PyMODINIT_FUNC PyInit_methdescr(void) {
  PyObject *m = PyModule_Create(&def), *h;
  if (!m || PyType_Ready(&Marked) || PyType_Ready(&Plain) || PyType_Ready(&Bare) || PyType_Ready(&Dicted) || !(h = PyType_FromSpec(&spec))) return NULL;
  PyModule_AddObjectRef(m, "Marked", (PyObject *)&Marked); PyModule_AddObjectRef(m, "Plain", (PyObject *)&Plain); PyModule_AddObjectRef(m, "Heap", h);
  PyModule_AddObjectRef(m, "Bare", (PyObject *)&Bare); PyModule_AddObjectRef(m, "Dicted", (PyObject *)&Dicted);
  return m;
}
