/* empty.py: a dict that C makes takes 499 bytes in LeanPython 34b8a42 and in 7234f46 (CPython 72); see differences.md */
#include <Python.h>
/* fill(kind, n): a list of n new objects */
static PyObject *fill(PyObject *m, PyObject *a) {
    int k; Py_ssize_t n; if (!PyArg_ParseTuple(a, "in", &k, &n)) return NULL;
    PyObject *l = PyList_New(n); if (!l) return NULL;
    for (Py_ssize_t i = 0; i < n; i++) {
        PyObject *x = k == 0 ? PyDict_New() : k == 1 ? _PyDict_NewPresized(0) : k == 2 ? _PyDict_NewPresized(1) : k == 3 ? PyDict_New() : PyList_New(0);
        if (!x) { Py_DECREF(l); return NULL; }
        if (k == 3 && PyDict_SetItem(x, Py_None, Py_None)) { Py_DECREF(l); return NULL; }
        PyList_SET_ITEM(l, i, x);
    }
    return l;
}
static PyMethodDef f[] = {{"fill", fill, METH_VARARGS, 0}, {0}};
static struct PyModuleDef d = {PyModuleDef_HEAD_INIT, "empty", 0, -1, f};
PyMODINIT_FUNC PyInit_empty(void) { return PyModule_Create(&d); }
