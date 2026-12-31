#include <Python.h>
/* An address of items that is kept over returns to Python. */
static PyObject *lst; static PyObject **items;
static PyObject *keep(PyObject *m, PyObject *l) { Py_XSETREF(lst, Py_NewRef(l)); items = ((PyListObject *)l)->ob_item; Py_RETURN_NONE; }
static PyObject *drop(PyObject *m, PyObject *a) { Py_CLEAR(lst); items = NULL; Py_RETURN_NONE; }
static PyObject *same(PyObject *m, PyObject *a) { return PyBool_FromLong(items == ((PyListObject *)lst)->ob_item); }
static PyObject *put(PyObject *m, PyObject *a) { Py_ssize_t i; PyObject *v; if (!PyArg_ParseTuple(a, "nO", &i, &v)) return NULL;
  PyObject *o = items[i]; items[i] = Py_NewRef(v); Py_XDECREF(o); Py_RETURN_NONE; }
/* As Cython appends: in the room that is left, if the list has some. */
static PyObject *more(PyObject *m, PyObject *a) { PyObject *l, *v; if (!PyArg_ParseTuple(a, "OO", &l, &v)) return NULL;
  PyListObject *L = (PyListObject *)l; Py_ssize_t n = Py_SIZE(l);
  if (L->allocated > n && n > L->allocated / 2) { L->ob_item[n] = Py_NewRef(v); Py_SET_SIZE(l, n + 1); } else if (PyList_Append(l, v) < 0) return NULL;
  Py_RETURN_NONE; }
static PyMethodDef M[] = {{"keep", keep, METH_O}, {"drop", drop, METH_NOARGS}, {"same", same, METH_NOARGS}, {"put", put, METH_VARARGS}, {"more", more, METH_VARARGS}, {0}};
static struct PyModuleDef D = {PyModuleDef_HEAD_INIT, "kept", 0, -1, M};
PyMODINIT_FUNC PyInit_kept(void) { return PyModule_Create(&D); }
