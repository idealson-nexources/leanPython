/* Two types whose tp_new differ: a class with both takes the one of its tp_base, wherever it stands in the MRO. */
#include <Python.h>
typedef struct { PyObject_HEAD PyObject *v; } Full;
static PyObject *bare(PyTypeObject *t) {
    PyObject *none = PyTuple_New(0), *o = PyBaseObject_Type.tp_new(t, none, NULL);
    Py_DECREF(none); return o;
}
static PyObject *plain_new(PyTypeObject *t, PyObject *a, PyObject *k) { puts("plain_new"); fflush(stdout); return bare(t); }
static PyObject *full_new(PyTypeObject *t, PyObject *a, PyObject *k) {
    puts("full_new"); fflush(stdout);
    Full *o = (Full *)bare(t);
    if (o) o->v = Py_NewRef(Py_None);
    return (PyObject *)o;
}
static int init(PyObject *s, PyObject *a, PyObject *k) { return 0; }
static PyObject *get(PyObject *s, PyObject *n) { PyObject *v = ((Full *)s)->v; return v ? Py_NewRef(v) : PyUnicode_FromString("NULL"); }
static void full_dealloc(PyObject *s) {
    PyTypeObject *t = Py_TYPE(s);
    Py_CLEAR(((Full *)s)->v); t->tp_free(s); Py_DECREF(t);
}
static PyMethodDef methods[] = {{"get", get, METH_NOARGS}, {NULL}};
static PyType_Slot plain_slots[] = {{Py_tp_new, plain_new}, {Py_tp_init, init}, {0}};
static PyType_Slot full_slots[] = {{Py_tp_new, full_new}, {Py_tp_methods, methods}, {Py_tp_dealloc, full_dealloc}, {Py_tp_init, init}, {0}};
static PyType_Spec plain_spec = {"bases.Plain", sizeof(PyObject), 0, Py_TPFLAGS_DEFAULT | Py_TPFLAGS_BASETYPE, plain_slots};
static PyType_Spec full_spec = {"bases.Full", sizeof(Full), 0, Py_TPFLAGS_DEFAULT | Py_TPFLAGS_BASETYPE, full_slots};
static struct PyModuleDef def = {PyModuleDef_HEAD_INIT, "bases", NULL, -1};
PyMODINIT_FUNC PyInit_bases(void) {
    PyObject *m = PyModule_Create(&def);
    PyModule_AddObject(m, "Plain", PyType_FromSpec(&plain_spec)); PyModule_AddObject(m, "Full", PyType_FromSpec(&full_spec));
    return m;
}
