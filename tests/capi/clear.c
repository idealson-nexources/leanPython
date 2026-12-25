/* What a collection ends while C has cells, lists and dicts that lead to it: the classes of the objects go in the same collection, and tp_clear changes a container. */
#include <Python.h>
typedef struct { PyObject_HEAD PyObject *it, *change; } Box;
static int box_traverse(Box *b, visitproc visit, void *arg) { Py_VISIT(b->it); Py_VISIT(b->change); return 0; }
static int cleared, freed;
static int box_clear(Box *b) {
    PyObject *o = b->change; cleared++; b->change = NULL;
    if (o) {
        PyObject *x = PyLong_FromLong(100000); int e = 0; if (!x) PyErr_WriteUnraisable(NULL);
        if (PyDict_Check(o)) { PyDict_Clear(o); e = PyDict_SetItemString(o, "new", x) || !PyDict_GetItemString(o, "new") || PyDict_SetItemString(o, "last", x) || !PyDict_GetItemString(o, "last") || PyDict_DelItemString(o, "new"); }
        else if (PyList_Check(o)) e = PyList_SetSlice(o, 0, PyList_GET_SIZE(o), NULL) || PyList_Append(o, x);
        else if (PySet_Check(o)) e = PySet_Clear(o) || PySet_Add(o, x);
        else if (PyCell_Check(o)) e = PyCell_Set(o, x);
        else if (PyCallable_Check(o)) { PyObject *r = PyObject_CallNoArgs(o); e = !r; Py_XDECREF(r); }
        if (e) PyErr_WriteUnraisable(NULL);
        Py_XDECREF(x); Py_DECREF(o);
    }
    Py_CLEAR(b->it); return 0;
}
static void box_free(Box *b) { PyObject_GC_UnTrack(b); freed++; Py_CLEAR(b->it); Py_CLEAR(b->change); Py_TYPE(b)->tp_free(b); }
static PyObject *box_new(PyTypeObject *t, PyObject *a, PyObject *k) {
    PyObject *o, *c = NULL; if (!PyArg_ParseTuple(a, "O|O", &o, &c)) return NULL;
    Box *b = (Box *)t->tp_alloc(t, 0); if (b) { b->it = Py_NewRef(o); b->change = Py_XNewRef(c); } return (PyObject *)b;
}
static PyTypeObject BoxT = {PyVarObject_HEAD_INIT(0, 0) .tp_name = "clear.Box", .tp_basicsize = sizeof(Box), .tp_flags = Py_TPFLAGS_DEFAULT | Py_TPFLAGS_HAVE_GC | Py_TPFLAGS_BASETYPE,
    .tp_new = box_new, .tp_dealloc = (destructor)box_free, .tp_traverse = (traverseproc)box_traverse, .tp_clear = (inquiry)box_clear};
/* what it holds is borrowed, which the container keeps */
static PyObject *lend(PyObject *m, PyObject *o) {
    Py_ssize_t n = 0, pos = 0; PyObject *k, *v;
    if (PyDict_Check(o)) while (PyDict_Next(o, &pos, &k, &v)) n += PyDict_GetItem(o, k) == v;
    else if (PyList_Check(o)) for (; n < PyList_GET_SIZE(o) && PyList_GET_ITEM(o, n); n++);
    else if (PyCell_Check(o)) n = PyCell_GET(o) != NULL;
    else if (PySet_Check(o)) n = PySet_GET_SIZE(o);
    return PyLong_FromSsize_t(n);
}
static PyObject *numbers(PyObject *m, PyObject *a) { PyObject *r = Py_BuildValue("ii", cleared, freed); cleared = freed = 0; return r; }
static PyMethodDef d[] = {{"lend", lend, METH_O}, {"numbers", numbers, METH_NOARGS}, {0}};
static struct PyModuleDef M = {PyModuleDef_HEAD_INIT, "clear", 0, -1, d};
PyMODINIT_FUNC PyInit_clear(void) { PyObject *m = PyModule_Create(&M); if (!m || PyType_Ready(&BoxT)) return NULL; PyModule_AddObjectRef(m, "Box", (PyObject *)&BoxT); return m; }
