/* Blocks that C ends or moves by itself, although they stood for a value of the interpreter: nothing may be left at their old address. */
#include <Python.h>

/* What came goes back as this returns. A capsule ends in `PyCapsule_Type.tp_dealloc`, a function of C, whoever made the capsule. */
static PyObject *show(PyObject *m, PyObject *a) {
  PyObject *x = PyTuple_GET_ITEM(a, 0);
  return Py_BuildValue("si", Py_TYPE(x)->tp_name, Py_REFCNT(x) > 0);
}
static PyObject *same(PyObject *m, PyObject *a) { return Py_NewRef(PyTuple_GET_ITEM(a, 0)); }

/* A tuple of a class of C gets more items after a function of Python saw it. */
static PyTypeObject Row = {PyVarObject_HEAD_INIT(NULL, 0) "gone.Row", .tp_flags = Py_TPFLAGS_DEFAULT, .tp_base = &PyTuple_Type};
static PyObject *grow(PyObject *m, PyObject *a) {
  Py_ssize_t n;
  PyObject *f;
  if (!PyArg_ParseTuple(a, "On", &f, &n)) return NULL;
  PyTupleObject *r = (PyTupleObject *)Row.tp_alloc(&Row, 2);
  if (!r) return NULL;
  for (Py_ssize_t i = 0; i < 2; i++) r->ob_item[i] = PyLong_FromSsize_t(i);
  Py_XDECREF(PyObject_CallOneArg(f, (PyObject *)r));
  if (PyErr_Occurred() || Py_REFCNT(r) != 1) return (PyObject *)r;
  PyObject_GC_UnTrack(r);
  r = PyObject_GC_Resize(PyTupleObject, r, n);
  if (!r) return NULL;
  for (Py_ssize_t i = 2; i < n; i++) r->ob_item[i] = PyLong_FromSsize_t(i);
  PyObject_GC_Track(r);
  return (PyObject *)r;
}
static PyMethodDef defs[] = {{"show", show, METH_VARARGS}, {"same", same, METH_VARARGS}, {"grow", grow, METH_VARARGS}, {0}};
static struct PyModuleDef def = {PyModuleDef_HEAD_INIT, "gone", 0, -1, defs};
PyMODINIT_FUNC PyInit_gone(void) {
  if (PyType_Ready(&Row) < 0) return NULL;
  return PyModule_Create(&def);
}
