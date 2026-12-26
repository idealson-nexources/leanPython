// Truth and attributes of objects of C, asked by the slots of their types, from C and from Python
#include <Python.h>
typedef struct { PyObject_HEAD long n; } Num;
static PyObject *num_new(PyTypeObject *t, PyObject *a, PyObject *k) {
    long n = 0;
    if (!PyArg_ParseTuple(a, "|l", &n)) return NULL;
    Num *u = (Num *)t->tp_alloc(t, 0);
    if (u) u->n = n;
    return (PyObject *)u;
}
static int num_bool(Num *u) {
    if (u->n == -1) { PyErr_SetString(PyExc_ValueError, "neither"); return -1; }
    return u->n > 0 ? (int)u->n : 0;
}
static Py_ssize_t num_len(Num *u) {
    if (u->n == -1) { PyErr_SetString(PyExc_KeyError, "no length"); return -1; }
    return u->n;
}
static PyNumberMethods as_number = { .nb_bool = (inquiry)num_bool };
static PyMappingMethods as_mapping = { .mp_length = (lenfunc)num_len };
static PySequenceMethods as_sequence = { .sq_length = (lenfunc)num_len };
#define FLAGS .tp_basicsize = sizeof(Num), .tp_flags = Py_TPFLAGS_DEFAULT | Py_TPFLAGS_BASETYPE, .tp_new = num_new
static PyObject *plus(PyObject *s, PyObject *x) { return PyLong_FromLong(((Num *)s)->n + PyLong_AsLong(x)); }
static PyMethodDef num_methods[] = {{"plus", plus, METH_O}, {0}};
static PyTypeObject Bool_Type = { PyVarObject_HEAD_INIT(NULL, 0) .tp_name = "truth.Bool", FLAGS, .tp_as_number = &as_number, .tp_as_mapping = &as_mapping, .tp_methods = num_methods };
static PyTypeObject Map_Type = { PyVarObject_HEAD_INIT(NULL, 0) .tp_name = "truth.Map", FLAGS, .tp_as_mapping = &as_mapping };
static PyTypeObject Seq_Type = { PyVarObject_HEAD_INIT(NULL, 0) .tp_name = "truth.Seq", FLAGS, .tp_as_sequence = &as_sequence };
static PyTypeObject None_Type = { PyVarObject_HEAD_INIT(NULL, 0) .tp_name = "truth.Bare", FLAGS };
// what binds itself, as the functions of Cython do
static PyObject *bind_get(PyObject *f, PyObject *o, PyObject *t) {
    if (((Num *)f)->n == -1) { PyErr_SetString(PyExc_AttributeError, "hidden"); return NULL; }
    if (((Num *)f)->n == -2) { PyErr_SetString(PyExc_OSError, "lost"); return NULL; }
    return Py_BuildValue("lOO", ((Num *)f)->n, o ? (PyObject *)Py_TYPE(o) : Py_None, t ? t : Py_None);
}
static PyTypeObject Bind_Type = { PyVarObject_HEAD_INIT(NULL, 0) .tp_name = "truth.Bind", FLAGS, .tp_descr_get = bind_get };
// its own access to attributes, then the ordinary one
static PyObject *own_get(PyObject *o, PyObject *n) {
    if (PyUnicode_CompareWithASCIIString(n, "own") == 0) return PyUnicode_FromString("mine");
    return PyObject_GenericGetAttr(o, n);
}
static PyTypeObject Own_Type = { PyVarObject_HEAD_INIT(NULL, 0) .tp_name = "truth.Own", FLAGS, .tp_getattro = own_get };
static PyObject *is_true(PyObject *m, PyObject *o) { int r = PyObject_IsTrue(o); return r < 0 ? NULL : PyLong_FromLong(r); }
static PyObject *is_not(PyObject *m, PyObject *o) { int r = PyObject_Not(o); return r < 0 ? NULL : PyLong_FromLong(r); }
static PyObject *get(PyObject *m, PyObject *a) {
    PyObject *o, *n;
    if (!PyArg_ParseTuple(a, "OO", &o, &n)) return NULL;
    return PyObject_GetAttr(o, n);
}
static PyObject *generic(PyObject *m, PyObject *a) {
    PyObject *o, *n;
    if (!PyArg_ParseTuple(a, "OO", &o, &n)) return NULL;
    return PyObject_GenericGetAttr(o, n);
}
static PyObject *look(PyObject *m, PyObject *a) {
    PyObject *o, *n, *r;
    if (!PyArg_ParseTuple(a, "OO", &o, &n)) return NULL;
    int k = _PyObject_LookupAttr(o, n, &r);
    if (k < 0) return NULL;
    return Py_BuildValue("iN", k, r ? r : Py_NewRef(Py_None));
}
static PyMethodDef methods[] = {{"is_true", is_true, METH_O}, {"is_not", is_not, METH_O}, {"get", get, METH_VARARGS}, {"generic", generic, METH_VARARGS}, {"look", look, METH_VARARGS}, {0}};
static struct PyModuleDef def = { PyModuleDef_HEAD_INIT, "truth", NULL, -1, methods };
PyMODINIT_FUNC PyInit_truth(void) {
    PyObject *m = PyModule_Create(&def);
    PyTypeObject *all[] = { &Bool_Type, &Map_Type, &Seq_Type, &None_Type, &Own_Type, &Bind_Type };
    for (int i = 0; i < 6; i++) if (PyType_Ready(all[i])) return NULL;
    for (int i = 0; m && i < 5; i++) {
        for (int k = 0; k < 4; k++) {
            static const char *names[] = { "zero", "one", "hidden", "lost" };
            PyObject *b = PyObject_CallFunction((PyObject *)&Bind_Type, "l", (long[]){0, 1, -1, -2}[k]);
            if (!b || PyDict_SetItemString(all[i]->tp_dict, names[k], b)) return NULL;
            Py_DECREF(b);
        }
        PyObject *plain = num_new(&None_Type, PyTuple_New(0), NULL);
        if (!plain || PyDict_SetItemString(all[i]->tp_dict, "plain", plain)) return NULL;
        Py_DECREF(plain);
        PyType_Modified(all[i]);
    }
    if (!m) return NULL;
    for (int i = 0; i < 6; i++) if (PyModule_AddType(m, all[i])) return NULL;
    return m;
}
