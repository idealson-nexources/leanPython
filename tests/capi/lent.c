/* Containers that C keeps between two calls, and that it reads and writes with macros alone, while Python changes them too. */
#define PY_SSIZE_T_CLEAN
#include <Python.h>

static PyObject *kept[64];
static int count;

static PyObject *keep(PyObject *m, PyObject *o) { kept[count] = Py_NewRef(o); return PyLong_FromLong(count++); }
static PyObject *drop(PyObject *m, PyObject *n) { while (count) Py_DECREF(kept[--count]); Py_RETURN_NONE; }
/* What the macros say of kept[n]: its size, and the items of a list. */
static PyObject *see(PyObject *m, PyObject *n) {
    PyObject *o = kept[PyLong_AsLong(n)];
    if (PyList_Check(o)) {
        PyObject *t = PyTuple_New(PyList_GET_SIZE(o));
        for (Py_ssize_t i = 0; i < PyList_GET_SIZE(o); i++) PyTuple_SET_ITEM(t, i, Py_NewRef(PyList_GET_ITEM(o, i)));
        return t;
    }
    if (PyByteArray_Check(o)) return PyBytes_FromStringAndSize(PyByteArray_AS_STRING(o), PyByteArray_GET_SIZE(o));
    return PyLong_FromSsize_t(PyDict_Check(o) ? PyDict_GET_SIZE(o) : PySet_GET_SIZE(o));
}
/* put(n, i, x): the macro takes no part of ours. */
static PyObject *put(PyObject *m, PyObject *a) {
    int n; Py_ssize_t i; PyObject *x;
    if (!PyArg_ParseTuple(a, "inO", &n, &i, &x)) return NULL;
    PyObject *old = PyList_GET_ITEM(kept[n], i);
    PyList_SET_ITEM(kept[n], i, Py_NewRef(x));
    Py_DECREF(old);
    Py_RETURN_NONE;
}
/* put, a call of Python, then what the macros see, all in one call of C. */
static PyObject *putcall(PyObject *m, PyObject *a) {
    int n; Py_ssize_t i; PyObject *x, *f;
    if (!PyArg_ParseTuple(a, "inOO", &n, &i, &x, &f)) return NULL;
    PyObject *old = PyList_GET_ITEM(kept[n], i);
    PyList_SET_ITEM(kept[n], i, Py_NewRef(x));
    Py_DECREF(old);
    PyObject *r = PyObject_CallNoArgs(f), *no = PyLong_FromLong(n);
    if (!r) return NULL;
    PyObject *s = see(m, no);
    Py_DECREF(no);
    return Py_BuildValue("NN", r, s);
}
/* As the loops of Cython: append in place while there is room, else by the function. */
static PyObject *append(PyObject *m, PyObject *a) {
    int n; PyObject *x;
    if (!PyArg_ParseTuple(a, "iO", &n, &x)) return NULL;
    PyListObject *l = (PyListObject *)kept[n];
    Py_ssize_t k = Py_SIZE(l);
    if (l->allocated > k && k > l->allocated / 2) { PyList_SET_ITEM(l, k, Py_NewRef(x)); Py_SET_SIZE(l, k + 1); }
    else if (PyList_Append((PyObject *)l, x) < 0) return NULL;
    Py_RETURN_NONE;
}
/* A list filled one item at a time, with calls of Python in between. */
static PyObject *fill(PyObject *m, PyObject *a) {
    int n; PyObject *f;
    if (!PyArg_ParseTuple(a, "iO", &n, &f)) return NULL;
    PyObject *l = PyList_New(n);
    for (int i = 0; i < n; i++) {
        PyObject *x = PyObject_CallFunction(f, "i", i);
        if (!x) { Py_DECREF(l); return NULL; }
        PyList_SET_ITEM(l, i, x);
    }
    return l;
}
/* A list of C that Python sees between its changes, made without calls as Cython does. */
static PyObject *grow(PyObject *m, PyObject *a) {
    int n; PyObject *f;
    if (!PyArg_ParseTuple(a, "iO", &n, &f)) return NULL;
    PyListObject *l = (PyListObject *)PyList_New(0);
    for (int i = 0; i < 2 * n; i++) {
        PyObject *r;
        if (i < n) {
            Py_ssize_t k = Py_SIZE(l);
            if (k < l->allocated) { PyList_SET_ITEM(l, k, PyLong_FromLong(1000 + i)); Py_SET_SIZE(l, k + 1); }
            else { PyObject *x = PyLong_FromLong(i); PyList_Append((PyObject *)l, x); Py_DECREF(x); }
        } else { Py_SET_SIZE(l, Py_SIZE(l) - 1); Py_DECREF(l->ob_item[Py_SIZE(l)]); }
        r = PyObject_CallFunctionObjArgs(f, l, NULL);
        if (!r) { Py_DECREF(l); return NULL; }
        Py_DECREF(r);
    }
    return (PyObject *)l;
}
static PyMethodDef methods[] = { {"keep", keep, METH_O}, {"drop", drop, METH_NOARGS}, {"see", see, METH_O}, {"put", put, METH_VARARGS}, {"putcall", putcall, METH_VARARGS},
    {"append", append, METH_VARARGS}, {"fill", fill, METH_VARARGS}, {"grow", grow, METH_VARARGS}, {0} };
static PyModuleDef def = { PyModuleDef_HEAD_INIT, "lent", 0, -1, methods };
PyMODINIT_FUNC PyInit_lent(void) { return PyModule_Create(&def); }
