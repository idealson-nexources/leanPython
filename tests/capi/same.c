/* Which object a text is when it goes to C and comes back: `is`, id(), and the address that C has. */
#define PY_SSIZE_T_CLEAN
#include <Python.h>

static PyObject *kept;
/* The address, which is id(). */
static PyObject *address(PyObject *self, PyObject *o) { return PyLong_FromVoidPtr(o); }
static PyObject *give(PyObject *self, PyObject *o) { return Py_NewRef(o); }
static PyObject *keep(PyObject *self, PyObject *o) { Py_XSETREF(kept, Py_NewRef(o)); Py_RETURN_NONE; }
static PyObject *take(PyObject *self, PyObject *none) { return Py_NewRef(kept); }
/* Are the arguments one object, and equal; read through the block of each. */
static PyObject *pair(PyObject *self, PyObject *args) {
  PyObject *a, *b;
  if (!PyArg_ParseTuple(args, "UU", &a, &b)) return NULL;
  Py_ssize_t n = PyUnicode_GET_LENGTH(a), i = 0;
  if (n == PyUnicode_GET_LENGTH(b)) while (i < n && PyUnicode_READ_CHAR(a, i) == PyUnicode_READ_CHAR(b, i)) i++; else n = -1;
  return Py_BuildValue("iii", a == b, i == n, PyUnicode_Compare(a, b));
}
/* What C makes of a text without a change. */
static PyObject *again(PyObject *self, PyObject *o) {
  PyObject *d = PyDict_New(), *k, *v;
  Py_ssize_t p = 0;
  if (PyDict_SetItem(d, o, o) < 0 || !PyDict_Next(d, &p, &k, &v)) return NULL;
  PyObject *s = PyObject_Str(o), *f = PyObject_Format(o, NULL), *u = PyUnicode_FromObject(o), *c = PyUnicode_Substring(o, 0, PyUnicode_GET_LENGTH(o));
  PyObject *r = Py_BuildValue("iiiiiii", k == o, v == o, PyDict_GetItemWithError(d, o) == o, s == o, f == o, u == o, c == o);
  Py_XDECREF(s); Py_XDECREF(f); Py_XDECREF(u); Py_XDECREF(c); Py_DECREF(d);
  return r;
}
/* The texts of one character of latin-1 are one object each, and so is the empty one. */
static PyObject *single(PyObject *self, PyObject *n) {
  long c = PyLong_AsLong(n);
  PyObject *a = c < 0 ? PyUnicode_FromString("") : PyUnicode_FromOrdinal(c), *b = c < 0 ? PyUnicode_New(0, 0) : PyUnicode_FromOrdinal(c);
  PyObject *r = Py_BuildValue("iN", a == b, a);
  Py_DECREF(b);
  return r;
}
static PyMethodDef m[] = {{"address", address, METH_O}, {"give", give, METH_O}, {"keep", keep, METH_O}, {"take", take, METH_NOARGS}, {"pair", pair, METH_VARARGS},
  {"again", again, METH_O}, {"single", single, METH_O}, {0}};
static struct PyModuleDef d = {PyModuleDef_HEAD_INIT, "same", 0, -1, m};
PyMODINIT_FUNC PyInit_same(void) { return PyModule_Create(&d); }
