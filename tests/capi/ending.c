/* The end of the program asked by C code: Py_Exit, and PyErr_PrintEx of a SystemExit */
#include <Python.h>
static PyObject *pr(PyObject *m, PyObject *a) { PyObject *e; int s; if (!PyArg_ParseTuple(a, "Oi", &e, &s)) return NULL; PyErr_SetObject((PyObject*)Py_TYPE(e), e); PyErr_PrintEx(s); Py_RETURN_NONE; }
static PyObject *ex(PyObject *m, PyObject *a) { int s; if (!PyArg_ParseTuple(a, "i", &s)) return NULL; Py_Exit(s); }
static PyMethodDef methods[] = {{"pr", pr, METH_VARARGS}, {"ex", ex, METH_VARARGS}, {NULL}};
static struct PyModuleDef def = {PyModuleDef_HEAD_INIT, "ending", NULL, -1, methods};
PyMODINIT_FUNC PyInit_ending(void) { return PyModule_Create(&def); }
