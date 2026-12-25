/* Buffers that C keeps between two calls, and reads and writes at their address alone, as arrays of NumPy do, while Python uses the object too. */
#define PY_SSIZE_T_CLEAN
#include <Python.h>

static Py_buffer held[64];
static int count;

static PyObject *hold(PyObject *m, PyObject *o) {
    if (PyObject_GetBuffer(o, &held[count], PyBUF_WRITABLE) < 0) return NULL;
    return PyLong_FromLong(count++);
}
static PyObject *drop(PyObject *m, PyObject *n) { while (count) PyBuffer_Release(&held[--count]); Py_RETURN_NONE; }
static PyObject *see(PyObject *m, PyObject *n) { Py_buffer *v = &held[PyLong_AsLong(n)]; return PyBytes_FromStringAndSize(v->buf, v->len); }
static PyObject *put(PyObject *m, PyObject *a) {
    int n, i, x;
    if (!PyArg_ParseTuple(a, "iii", &n, &i, &x)) return NULL;
    ((unsigned char *)held[n].buf)[i] = x;
    Py_RETURN_NONE;
}
static PyObject *place(PyObject *m, PyObject *n) { return PyLong_FromVoidPtr(held[PyLong_AsLong(n)].buf); }
static PyMethodDef methods[] = { {"hold", hold, METH_O}, {"drop", drop, METH_NOARGS}, {"see", see, METH_O}, {"put", put, METH_VARARGS}, {"place", place, METH_O}, {0} };
static PyModuleDef def = { PyModuleDef_HEAD_INIT, "held", 0, -1, methods };
PyMODINIT_FUNC PyInit_held(void) { return PyModule_Create(&def); }
