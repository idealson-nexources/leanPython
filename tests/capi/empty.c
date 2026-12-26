// PyCode_NewEmpty: a new code object each time, for the same place too
#include <Python.h>
static PyObject *empty(PyObject *m, PyObject *a) {
    const char *f, *n; int l;
    return PyArg_ParseTuple(a, "ssi", &f, &n, &l) ? (PyObject *)PyCode_NewEmpty(f, n, l) : NULL;
}
static PyMethodDef methods[] = {{"empty", empty, METH_VARARGS}, {0}};
static struct PyModuleDef def = { PyModuleDef_HEAD_INIT, "empty", NULL, -1, methods };
PyMODINIT_FUNC PyInit_empty(void) { return PyModule_Create(&def); }
