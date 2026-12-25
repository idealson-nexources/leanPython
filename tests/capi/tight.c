/* A holder of many objects that the collector does not see (it has no `tp_traverse`, like an array of numpy). */
#include <Python.h>
typedef struct { PyObject_HEAD Py_ssize_t n; PyObject **o; } Holder;
static PyObject *holder_new(PyTypeObject *t, PyObject *a, PyObject *k) {
  Py_ssize_t n; if (!PyArg_ParseTuple(a, "n", &n)) return NULL;
  Holder *h = (Holder *)t->tp_alloc(t, 0); if (h) { h->n = n; h->o = PyMem_Calloc(n + 1, sizeof(PyObject *)); }
  return (PyObject *)h;
}
static void holder_free(Holder *h) {
  for (Py_ssize_t i = 0; i < h->n; i++) Py_XDECREF(h->o[i]);
  PyMem_Free(h->o); Py_TYPE(h)->tp_free(h);
}
static Py_ssize_t holder_len(Holder *h) { return h->n; }
static PyObject *holder_get(Holder *h, Py_ssize_t i) {
  if (i < 0 || i >= h->n) { PyErr_SetString(PyExc_IndexError, "index"); return NULL; }
  return Py_NewRef(h->o[i] ? h->o[i] : Py_None);
}
static int holder_set(Holder *h, Py_ssize_t i, PyObject *v) {
  if (i < 0 || i >= h->n) { PyErr_SetString(PyExc_IndexError, "index"); return -1; }
  Py_XINCREF(v); Py_XSETREF(h->o[i], v); return 0;
}
static PySequenceMethods seq = {.sq_length = (lenfunc)holder_len, .sq_item = (ssizeargfunc)holder_get, .sq_ass_item = (ssizeobjargproc)holder_set};
static PyTypeObject HolderType = { PyVarObject_HEAD_INIT(NULL, 0) .tp_name = "tight.Holder", .tp_basicsize = sizeof(Holder), .tp_flags = Py_TPFLAGS_DEFAULT,
  .tp_new = holder_new, .tp_dealloc = (destructor)holder_free, .tp_as_sequence = &seq };
static struct PyModuleDef d = {PyModuleDef_HEAD_INIT, "tight", 0, -1, NULL};
PyMODINIT_FUNC PyInit_tight(void) { PyObject *m = PyModule_Create(&d); return PyModule_AddType(m, &HolderType) < 0 ? NULL : m; }
