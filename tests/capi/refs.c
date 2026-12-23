/* The count of references that a method sees on its object: containers that change size look at it (resize() of NumPy's arrays). */
#include <Python.h>

typedef struct { PyObject_HEAD } Thing;
static PyObject *none(PyObject *s, PyObject *u) { return PyLong_FromSsize_t(Py_REFCNT(s)); }
static PyObject *var(PyObject *s, PyObject *args) { return PyLong_FromSsize_t(Py_REFCNT(s)); }
static PyObject *kw(PyObject *s, PyObject *args, PyObject *k) { return PyLong_FromSsize_t(Py_REFCNT(s)); }
static PyObject *fast(PyObject *s, PyObject *const *a, Py_ssize_t n) { return PyLong_FromSsize_t(Py_REFCNT(s)); }
static PyObject *sum(PyObject *s, PyObject *o) { return PyLong_FromSsize_t(Py_REFCNT(s)); }
static PyObject *of(PyObject *m, PyObject *o) { return PyLong_FromSsize_t(Py_REFCNT(o)); }
static PyMethodDef meths[] = {{"none", none, METH_NOARGS}, {"var", var, METH_VARARGS}, {"kw", (PyCFunction)kw, METH_VARARGS | METH_KEYWORDS},
                              {"fast", (PyCFunction)fast, METH_FASTCALL}, {0}};
static PyNumberMethods num = {.nb_add = sum};
static PyTypeObject T = {PyVarObject_HEAD_INIT(NULL, 0) "refs.Thing", sizeof(Thing), .tp_flags = Py_TPFLAGS_DEFAULT | Py_TPFLAGS_BASETYPE, .tp_methods = meths,
                         .tp_new = PyType_GenericNew, .tp_as_number = &num};
static PyMethodDef defs[] = {{"of", of, METH_O}, {0}};
static struct PyModuleDef def = {PyModuleDef_HEAD_INIT, "refs", 0, -1, defs};
PyMODINIT_FUNC PyInit_refs(void) {
  if (PyType_Ready(&T) < 0) return NULL;
  PyObject *m = PyModule_Create(&def);
  PyModule_AddObjectRef(m, "Thing", (PyObject *)&T);
  return m;
}
