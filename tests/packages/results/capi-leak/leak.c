/* A container made in C that holds a value made in C, and is given up. run.sh: bytes lost each time, with CPython and here. */
#include <Python.h>
static PyObject* value(int k) {
    PyObject *x = PyLong_FromLong(1000), *v;
    if (k == 0) { v = PyList_New(1); PyList_SET_ITEM(v, 0, x); return v; }
    if (k == 1) { v = PyTuple_New(1); PyTuple_SET_ITEM(v, 0, x); return v; }
    if (k == 2) { v = PyDict_New(); PyDict_SetItemString(v, "a", x); Py_DECREF(x); return v; }
    if (k == 3) { v = PySet_New(NULL); PySet_Add(v, x); Py_DECREF(x); return v; }
    if (k == 4) { Py_DECREF(x); return PyBytes_FromStringAndSize("0123456789", 10); }
    if (k == 5) { Py_DECREF(x); return PyList_New(0); }
    Py_DECREF(x); return PyByteArray_FromStringAndSize("0123456789", 10);
}
static PyObject* make(PyObject* self, PyObject* a) {
    int c, k; if (!PyArg_ParseTuple(a, "ii", &c, &k)) return NULL;
    PyObject *o, *v = value(k);
    if (c == 0) { o = PyDict_New(); PyDict_SetItemString(o, "t", v); Py_DECREF(v); }
    else if (c == 1) { o = PyList_New(1); PyList_SET_ITEM(o, 0, v); }
    else if (c == 2) { o = PyTuple_New(1); PyTuple_SET_ITEM(o, 0, v); }
    else if (c == 3) { o = PyList_New(0); PyList_Append(o, v); Py_DECREF(v); }
    else o = v;
    return o;
}
static PyMethodDef methods[] = {{"make", make, METH_VARARGS, NULL}, {NULL}};
static struct PyModuleDef def = {PyModuleDef_HEAD_INIT, "leak", NULL, -1, methods};
PyMODINIT_FUNC PyInit_leak(void) { return PyModule_Create(&def); }
