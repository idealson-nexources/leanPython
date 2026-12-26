// `in` on objects of C, asked by their slot `sq_contains`: an answer, an error, subclasses in Python, types without the slot; objects of C that end one after the other
#include <Python.h>
typedef struct { PyObject_HEAD long n; } Upto;
static int alive;
static PyObject *upto_new(PyTypeObject *t, PyObject *a, PyObject *k) {
    long n = 0;
    if (!PyArg_ParseTuple(a, "|l", &n)) return NULL;
    Upto *u = (Upto *)t->tp_alloc(t, 0);
    if (u) { u->n = n; alive++; }
    return (PyObject *)u;
}
static void upto_dealloc(PyObject *u) { alive--; Py_TYPE(u)->tp_free(u); }
static int upto_has(Upto *u, PyObject *x) {
    if (x == Py_None) return 7;
    long i = PyLong_AsLong(x);
    if (i == -1 && PyErr_Occurred()) return -1;
    return 0 <= i && i < u->n;
}
static Py_ssize_t upto_len(Upto *u) { return u->n; }
static PyObject *upto_item(Upto *u, Py_ssize_t i) {
    if (i < 0 || i >= u->n) { PyErr_SetString(PyExc_IndexError, "end"); return NULL; }
    return PyLong_FromSsize_t(i * 10);
}
static PyObject *upto_part(Upto *u, void *c) { return PyObject_CallFunction((PyObject *)Py_TYPE(u), "l", u->n - 1); }
static PyGetSetDef upto_get[] = {{"part", (getter)upto_part}, {0}};
static PySequenceMethods has_seq = { .sq_length = (lenfunc)upto_len, .sq_item = (ssizeargfunc)upto_item, .sq_contains = (objobjproc)upto_has };
static PySequenceMethods items_seq = { .sq_length = (lenfunc)upto_len, .sq_item = (ssizeargfunc)upto_item };
static PyTypeObject Has_Type = { PyVarObject_HEAD_INIT(NULL, 0) .tp_name = "hasslot.Has", .tp_basicsize = sizeof(Upto), .tp_flags = Py_TPFLAGS_DEFAULT | Py_TPFLAGS_BASETYPE,
    .tp_new = upto_new, .tp_dealloc = upto_dealloc, .tp_as_sequence = &has_seq, .tp_getset = upto_get };
static PyTypeObject Items_Type = { PyVarObject_HEAD_INIT(NULL, 0) .tp_name = "hasslot.Items", .tp_basicsize = sizeof(Upto), .tp_flags = Py_TPFLAGS_DEFAULT | Py_TPFLAGS_BASETYPE,
    .tp_new = upto_new, .tp_dealloc = upto_dealloc, .tp_as_sequence = &items_seq, .tp_getset = upto_get };
static PyTypeObject Bare_Type = { PyVarObject_HEAD_INIT(NULL, 0) .tp_name = "hasslot.Bare", .tp_basicsize = sizeof(Upto), .tp_flags = Py_TPFLAGS_DEFAULT,
    .tp_new = upto_new, .tp_dealloc = upto_dealloc };
static PyObject *count(PyObject *m, PyObject *a) { return PyLong_FromLong(alive); }
static PyObject *has(PyObject *m, PyObject *a) {
    PyObject *o, *x;
    if (!PyArg_ParseTuple(a, "OO", &o, &x)) return NULL;
    int r = PySequence_Contains(o, x);
    return r < 0 ? NULL : PyBool_FromLong(r);
}
static PyObject *number(PyObject *m, PyObject *a) {
    PyObject *o, *x;
    if (!PyArg_ParseTuple(a, "OO", &o, &x)) return NULL;
    int r = PySequence_Contains(o, x);
    return PyErr_Occurred() ? NULL : PyLong_FromLong(r);
}
static PyMethodDef methods[] = {{"number", number, METH_VARARGS}, {"alive", count, METH_NOARGS}, {"has", has, METH_VARARGS}, {0}};
static struct PyModuleDef def = { PyModuleDef_HEAD_INIT, "hasslot", NULL, -1, methods };
PyMODINIT_FUNC PyInit_hasslot(void) {
    PyObject *m = PyModule_Create(&def);
    if (!m || PyModule_AddType(m, &Has_Type) || PyModule_AddType(m, &Items_Type) || PyModule_AddType(m, &Bare_Type)) return NULL;
    return m;
}
