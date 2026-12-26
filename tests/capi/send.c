// PyIter_Next and PyIter_Send on iterators of C (tp_iternext, am_send), on subclasses in Python and on generators; calls within calls that leave much to release
#include <Python.h>
typedef struct { PyObject_HEAD long n, end; PyObject *how; } Steps;
static PyObject *steps_new(PyTypeObject *t, PyObject *a, PyObject *k) {
    long end = 0; PyObject *how = Py_None;
    if (!PyArg_ParseTuple(a, "|lO", &end, &how)) return NULL;
    Steps *s = (Steps *)t->tp_alloc(t, 0);
    if (s) { s->end = end; s->how = Py_NewRef(how); }
    return (PyObject *)s;
}
static void steps_dealloc(Steps *s) { Py_XDECREF(s->how); Py_TYPE(s)->tp_free(s); }
// at the end: nothing set for None, an exception raised as it is, anything else the value of a StopIteration
static PyObject *steps_next(Steps *s) {
    if (s->n < s->end) return PyLong_FromLong(s->n++);
    if (s->how == Py_None) return NULL;
    if (PyExceptionInstance_Check(s->how)) PyErr_SetObject((PyObject *)Py_TYPE(s->how), s->how);
    else PyErr_SetObject(PyExc_StopIteration, s->how);
    return NULL;
}
static PySendResult steps_send(Steps *s, PyObject *arg, PyObject **res) {
    if (s->n < s->end) { s->n++; *res = Py_BuildValue("(sO)", "sent", arg); return PYGEN_NEXT; }
    if (PyExceptionInstance_Check(s->how)) { *res = NULL; PyErr_SetObject((PyObject *)Py_TYPE(s->how), s->how); return PYGEN_ERROR; }
    *res = Py_NewRef(s->how); return PYGEN_RETURN;
}
static PyObject *steps_method(Steps *s, PyObject *arg) { return Py_BuildValue("(sO)", "method", arg); }
static PyMethodDef steps_methods[] = {{"send", (PyCFunction)steps_method, METH_O}, {0}};
static PyAsyncMethods steps_async = { .am_send = (sendfunc)steps_send };
#define TYPE(N, ...) static PyTypeObject N##_Type = { PyVarObject_HEAD_INIT(NULL, 0) .tp_name = "send." #N, .tp_basicsize = sizeof(Steps), \
    .tp_flags = Py_TPFLAGS_DEFAULT | Py_TPFLAGS_BASETYPE, .tp_new = steps_new, .tp_dealloc = (destructor)steps_dealloc, __VA_ARGS__ }
TYPE(Plain, .tp_iter = PyObject_SelfIter, .tp_iternext = (iternextfunc)steps_next, .tp_methods = steps_methods);
TYPE(Sender, .tp_iter = PyObject_SelfIter, .tp_iternext = (iternextfunc)steps_next, .tp_methods = steps_methods, .tp_as_async = &steps_async);
static PyObject *next_(PyObject *m, PyObject *o) {
    PyObject *r = PyIter_Next(o);
    return r ? r : PyErr_Occurred() ? NULL : PyUnicode_FromString("the end");
}
static PyObject *send_(PyObject *m, PyObject *a) {
    PyObject *o, *x, *r = NULL;
    if (!PyArg_ParseTuple(a, "OO", &o, &x)) return NULL;
    int k = PyIter_Send(o, x, &r);
    if (k == PYGEN_ERROR) return r ? PyUnicode_FromString("a result with an error") : NULL;
    if (PyErr_Occurred()) return NULL;
    return Py_BuildValue("(sN)", k == PYGEN_NEXT ? "next" : "return", r);
}
// `n` calls within one another through the interpreter, each with `texts` that C borrows and releases
static PyObject *deep(PyObject *m, PyObject *a) {
    PyObject *f, *l; long n, texts;
    if (!PyArg_ParseTuple(a, "OllO", &f, &n, &texts, &l)) return NULL;
    for (long i = 0; i < texts; i++) {
        PyObject *x = PySequence_GetItem(l, i % PyList_Size(l));
        if (!x) return NULL;
        Py_DECREF(x);
        if (PyObject_Length(x) != 3) return NULL;
    }
    if (n == 0) return PyLong_FromLong(0);
    PyObject *r = PyObject_CallFunction(f, "OllO", f, n - 1, texts, l);
    if (!r) return NULL;
    long v = PyLong_AsLong(r); Py_DECREF(r);
    return PyLong_FromLong(v + texts);
}
static PyMethodDef methods[] = {{"next_", next_, METH_O}, {"send_", send_, METH_VARARGS}, {"deep", deep, METH_VARARGS}, {0}};
static struct PyModuleDef def = { PyModuleDef_HEAD_INIT, "send", NULL, -1, methods };
PyMODINIT_FUNC PyInit_send(void) {
    PyObject *m = PyModule_Create(&def);
    if (!m || PyModule_AddType(m, &Plain_Type) || PyModule_AddType(m, &Sender_Type)) return NULL;
    return m;
}
