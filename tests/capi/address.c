/* An object stays where it is as long as it lives. */
#include <Python.h>

static PyObject *addr(PyObject *m, PyObject *x) { return PyLong_FromVoidPtr(x); }
static PyObject *known;
/* An address without a reference, as C code keeps when a container of its own has the object. */
static PyObject *note(PyObject *m, PyObject *x) { known = x; Py_RETURN_NONE; }
static PyObject *get(PyObject *m, PyObject *u) { return Py_NewRef(known); }
static PyObject *text(PyObject *m, PyObject *u) { return PyObject_Repr(known); }
static PyObject *is(PyObject *m, PyObject *x) { return PyBool_FromLong(x == known); }
/* References taken from the address and given back later. */
static PyObject *take(PyObject *m, PyObject *u) { Py_INCREF(known); Py_RETURN_NONE; }
static PyObject *give(PyObject *m, PyObject *u) { Py_DECREF(known); Py_RETURN_NONE; }

static PyMethodDef defs[] = {{"addr", addr, METH_O}, {"note", note, METH_O}, {"get", get, METH_NOARGS}, {"text", text, METH_NOARGS}, {"is_", is, METH_O},
                             {"take", take, METH_NOARGS}, {"give", give, METH_NOARGS}, {0}};
static struct PyModuleDef def = {PyModuleDef_HEAD_INIT, "address", 0, -1, defs};
PyMODINIT_FUNC PyInit_address(void) { return PyModule_Create(&def); }
