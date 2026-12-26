// Texts that are not ASCII: what C reads in their characters, and texts whose characters C wrote
#include <Python.h>
static PyObject *look(PyObject *m, PyObject *s) {
    if (!PyUnicode_Check(s)) { PyErr_SetString(PyExc_TypeError, "a text"); return NULL; }
    Py_ssize_t n = PyUnicode_GET_LENGTH(s);
    int kind = PyUnicode_KIND(s);
    const void *d = PyUnicode_DATA(s);
    PyObject *l = PyList_New(0);
    // the character after the last one is 0
    for (Py_ssize_t i = 0; l && i <= n; i++) {
        PyObject *x = PyLong_FromLong(PyUnicode_READ(kind, d, i));
        if (!x || PyList_Append(l, x)) return NULL;
        Py_DECREF(x);
    }
    return Py_BuildValue("iinN", kind, PyUnicode_IS_ASCII(s), n, l);
}
static PyObject *make(PyObject *m, PyObject *a) {
    PyObject *l;
    unsigned int most;
    if (!PyArg_ParseTuple(a, "O!I", &PyList_Type, &l, &most)) return NULL;
    Py_ssize_t n = PyList_GET_SIZE(l);
    PyObject *s = PyUnicode_New(n, most);
    if (!s) return NULL;
    int kind = PyUnicode_KIND(s);
    void *d = PyUnicode_DATA(s);
    for (Py_ssize_t i = 0; i < n; i++) PyUnicode_WRITE(kind, d, i, PyLong_AsLong(PyList_GET_ITEM(l, i)));
    return s;
}
static PyMethodDef methods[] = {{"look", look, METH_O}, {"make", make, METH_VARARGS}, {0}};
static struct PyModuleDef def = { PyModuleDef_HEAD_INIT, "wide", NULL, -1, methods };
PyMODINIT_FUNC PyInit_wide(void) { return PyModule_Create(&def); }
