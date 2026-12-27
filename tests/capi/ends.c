/* The order in which what C code gives back ends: the items of tuples and lists, the variables in the traceback of an exception.
   Not here (docs/next-language.md): objects among the arguments of the exception, a traceback that outlives it, and the arguments of a function of C. */
#include <Python.h>
#define NEW(f) PyObject_CallFunction(f, "i", i)
static PyObject *tuple(PyObject *m, PyObject *f) { PyObject *t = PyTuple_New(3); for (int i = 0; i < 3; i++) PyTuple_SET_ITEM(t, i, NEW(f)); Py_DECREF(t); Py_RETURN_NONE; }
static PyObject *list(PyObject *m, PyObject *f) { PyObject *t = PyList_New(3); for (int i = 0; i < 3; i++) PyList_SET_ITEM(t, i, NEW(f)); Py_DECREF(t); Py_RETURN_NONE; }
static PyObject *dict(PyObject *m, PyObject *f) { PyObject *t = PyDict_New(); for (int i = 0; i < 3; i++) { PyObject *k = PyLong_FromLong(i), *v = NEW(f); PyDict_SetItem(t, k, v); Py_DECREF(k); Py_DECREF(v); } Py_DECREF(t); Py_RETURN_NONE; }
/* the last reference to what a function gives, with a look of Python code at it before if `a` has a second item */
static PyObject *drop(PyObject *m, PyObject *a) { PyObject *r = PyObject_CallNoArgs(PyTuple_GET_ITEM(a, 0)); if (!r) return NULL;
  if (PyTuple_GET_SIZE(a) > 1) { PyObject *s = PyObject_CallOneArg(PyTuple_GET_ITEM(a, 1), r); if (!s) return NULL; Py_DECREF(s); } Py_DECREF(r); Py_RETURN_NONE; }
static PyObject *raised(PyObject *m, PyObject *f) { PyObject *r = PyObject_CallNoArgs(f); if (r) return r; PyErr_Clear(); Py_RETURN_NONE; }
static PyObject *fetched(PyObject *m, PyObject *f) { PyObject *r = PyObject_CallNoArgs(f), *t, *v, *b; if (r) return r; PyErr_Fetch(&t, &v, &b); PyErr_NormalizeException(&t, &v, &b); Py_XDECREF(t); Py_XDECREF(b); Py_XDECREF(v); Py_RETURN_NONE; }
static PyMethodDef d[] = {{"tuple", tuple, METH_O}, {"list", list, METH_O}, {"dict", dict, METH_O}, {"drop", drop, METH_VARARGS}, {"raised", raised, METH_O}, {"fetched", fetched, METH_O}, {0}};
static struct PyModuleDef md = {PyModuleDef_HEAD_INIT, "ends", 0, -1, d};
PyMODINIT_FUNC PyInit_ends(void) { return PyModule_Create(&md); }
