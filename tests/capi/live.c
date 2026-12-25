/* Functions of the API that run code of Python in the middle of a look at a container or at bytes, which that code changes. */
#define PY_SSIZE_T_CLEAN
#include <Python.h>

static PyObject *kept(PyObject *o) {
    if (o) return Py_NewRef(o);
    if (PyErr_Occurred()) return NULL;
    return PyUnicode_FromString("nothing");
}
static PyObject *get(PyObject *m, PyObject *a) {
    PyObject *d, *k;
    if (!PyArg_ParseTuple(a, "OO", &d, &k)) return NULL;
    return kept(PyDict_GetItemWithError(d, k));
}
static PyObject *has(PyObject *m, PyObject *a) {
    PyObject *d, *k;
    if (!PyArg_ParseTuple(a, "OO", &d, &k)) return NULL;
    int r = PyDict_Contains(d, k);
    return r < 0 ? NULL : PyLong_FromLong(r);
}
static PyObject *setdefault(PyObject *m, PyObject *a) {
    PyObject *d, *k, *v;
    if (!PyArg_ParseTuple(a, "OOO", &d, &k, &v)) return NULL;
    return kept(PyDict_SetDefault(d, k, v));
}
static PyObject *set(PyObject *m, PyObject *a) {
    PyObject *d, *k, *v;
    if (!PyArg_ParseTuple(a, "OOO", &d, &k, &v)) return NULL;
    /* the first call lends something of the dict to C, which the other functions must then look after */
    PyObject *x = PyDict_GetItemString(d, "x");
    if (PyDict_SetItem(d, k, v) < 0) return NULL;
    return kept(x == PyDict_GetItemString(d, "x") ? NULL : Py_False);
}
static PyObject *del(PyObject *m, PyObject *a) {
    PyObject *d, *k;
    if (!PyArg_ParseTuple(a, "OO", &d, &k)) return NULL;
    PyDict_GetItemString(d, "x");
    if (PyDict_DelItem(d, k) < 0) return NULL;
    Py_RETURN_NONE;
}
static PyObject *pop(PyObject *m, PyObject *a) {
    PyObject *d, *k, *v = NULL;
    if (!PyArg_ParseTuple(a, "OO|O", &d, &k, &v)) return NULL;
    PyDict_GetItemString(d, "x");
    return _PyDict_Pop(d, k, v);
}
static PyObject *merge(PyObject *m, PyObject *a) {
    PyObject *d, *e; int over;
    if (!PyArg_ParseTuple(a, "OOi", &d, &e, &over)) return NULL;
    if (_PyDict_MergeEx(d, e, over) < 0) return NULL;
    Py_RETURN_NONE;
}
static PyObject *pairs(PyObject *m, PyObject *a) {
    PyObject *d, *s; int over;
    if (!PyArg_ParseTuple(a, "OOi", &d, &s, &over)) return NULL;
    if (PyDict_MergeFromSeq2(d, s, over) < 0) return NULL;
    Py_RETURN_NONE;
}
static PyObject *count(PyObject *m, PyObject *a) {
    PyObject *s, *x;
    if (!PyArg_ParseTuple(a, "OO", &s, &x)) return NULL;
    Py_ssize_t n = PySequence_Count(s, x);
    return n < 0 ? NULL : PyLong_FromSsize_t(n);
}
static PyObject *cut(PyObject *m, PyObject *a) {
    PyObject *l; Py_ssize_t i, j;
    if (!PyArg_ParseTuple(a, "Onn", &l, &i, &j)) return NULL;
    if (PyList_SetSlice(l, i, j, NULL) < 0) return NULL;
    Py_RETURN_NONE;
}
static PyObject *decode(PyObject *m, PyObject *a) {
    PyObject *o; const char *enc, *err;
    if (!PyArg_ParseTuple(a, "Ozz", &o, &enc, &err)) return NULL;
    return PyUnicode_FromEncodedObject(o, enc, err);
}

/* An object of C that tells its end. */
typedef struct { PyObject_HEAD PyObject *told; int n; } End;
static int end_init(End *self, PyObject *a, PyObject *kw) {
    if (!PyArg_ParseTuple(a, "Oi", &self->told, &self->n)) return -1;
    Py_INCREF(self->told);
    return 0;
}
static void end_dealloc(End *self) {
    PyObject *n = PyLong_FromLong(self->n);
    if (self->told && n) PyList_Append(self->told, n);
    Py_XDECREF(n);
    Py_XDECREF(self->told);
    Py_TYPE(self)->tp_free((PyObject *)self);
}
static PyTypeObject EndType = {
    PyVarObject_HEAD_INIT(NULL, 0) .tp_name = "live.End", .tp_basicsize = sizeof(End), .tp_flags = Py_TPFLAGS_DEFAULT, .tp_new = PyType_GenericNew,
    .tp_init = (initproc)end_init, .tp_dealloc = (destructor)end_dealloc};

static PyMethodDef methods[] = { {"get", get, METH_VARARGS}, {"has", has, METH_VARARGS}, {"setdefault", setdefault, METH_VARARGS}, {"set", set, METH_VARARGS}, {"del_", del, METH_VARARGS},
    {"pop", pop, METH_VARARGS}, {"merge", merge, METH_VARARGS}, {"pairs", pairs, METH_VARARGS},
    {"count", count, METH_VARARGS}, {"cut", cut, METH_VARARGS}, {"decode", decode, METH_VARARGS}, {0} };
static PyModuleDef def = { PyModuleDef_HEAD_INIT, "live", 0, -1, methods };
PyMODINIT_FUNC PyInit_live(void) {
    PyObject *m = PyModule_Create(&def);
    if (m && PyModule_AddType(m, &EndType) < 0) return NULL;
    return m;
}
