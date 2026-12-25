// Iterators of C asked by their slots: ends told with and without `StopIteration`, with a value, a subclass of it, another exception; subclasses in Python
#include <Python.h>
typedef struct { PyObject_HEAD int left, mode; } Count;
static PyObject *stop_type;
static PyObject *count_new(PyTypeObject *t, PyObject *a, PyObject *k) {
    int n = 0, m = 0;
    if (!PyArg_ParseTuple(a, "|ii", &n, &m)) return NULL;
    Count *c = (Count *)t->tp_alloc(t, 0);
    if (c) { c->left = n; c->mode = m; }
    return (PyObject *)c;
}
static PyObject *count_next(Count *c) {
    if (c->left > 0) return PyLong_FromLong(c->left--);
    switch (c->mode) {
    case 1: PyErr_SetNone(PyExc_StopIteration); break;
    case 2: PyErr_SetObject(PyExc_StopIteration, PyLong_FromLong(42)); break;
    case 3: PyErr_SetString(stop_type, "mine"); break;
    case 4: PyErr_SetString(PyExc_KeyError, "broken"); break;
    }
    return NULL;
}
static PyObject *count_iter(PyObject *o) { return Py_NewRef(o); }
static PyTypeObject Count_Type = { PyVarObject_HEAD_INIT(NULL, 0) .tp_name = "iterslots.Count", .tp_basicsize = sizeof(Count), .tp_flags = Py_TPFLAGS_DEFAULT | Py_TPFLAGS_BASETYPE,
    .tp_new = count_new, .tp_iter = count_iter, .tp_iternext = (iternextfunc)count_next };
// only `tp_iter`: gives what it is told to
typedef struct { PyObject_HEAD PyObject *it; } Box;
static PyObject *box_new(PyTypeObject *t, PyObject *a, PyObject *k) {
    PyObject *o;
    if (!PyArg_ParseTuple(a, "O", &o)) return NULL;
    Box *b = (Box *)t->tp_alloc(t, 0);
    if (b) b->it = Py_NewRef(o);
    return (PyObject *)b;
}
static void box_dealloc(Box *b) { Py_XDECREF(b->it); Py_TYPE(b)->tp_free(b); }
static PyObject *box_iter(Box *b) {
    if (b->it == Py_None) { PyErr_SetString(PyExc_ValueError, "no iterator"); return NULL; }
    return Py_NewRef(b->it);
}
static PyTypeObject Box_Type = { PyVarObject_HEAD_INIT(NULL, 0) .tp_name = "iterslots.Box", .tp_basicsize = sizeof(Box), .tp_flags = Py_TPFLAGS_DEFAULT | Py_TPFLAGS_BASETYPE,
    .tp_new = box_new, .tp_dealloc = (destructor)box_dealloc, .tp_iter = (getiterfunc)box_iter };
// says that it is no iterator
static PyTypeObject Never_Type = { PyVarObject_HEAD_INIT(NULL, 0) .tp_name = "iterslots.Never", .tp_basicsize = sizeof(PyObject), .tp_flags = Py_TPFLAGS_DEFAULT,
    .tp_new = PyType_GenericNew, .tp_iter = count_iter, .tp_iternext = _PyObject_NextNotImplemented };
static struct PyModuleDef def = { PyModuleDef_HEAD_INIT, "iterslots", NULL, -1 };
PyMODINIT_FUNC PyInit_iterslots(void) {
    PyObject *m = PyModule_Create(&def);
    stop_type = PyErr_NewException("iterslots.Stop", PyExc_StopIteration, NULL);
    if (!m || !stop_type || PyModule_AddType(m, &Count_Type) || PyModule_AddType(m, &Box_Type) || PyModule_AddType(m, &Never_Type) || PyModule_AddObjectRef(m, "Stop", stop_type)) return NULL;
    return m;
}
