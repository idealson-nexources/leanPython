/* Another C function in `ml_meth` of a function or method that is there already (as time-machine does), and calls of `ml_meth` by hand. */
#define PY_SSIZE_T_CLEAN
#include <Python.h>

static PyMethodDef *def_of(PyObject *f) {
    if (PyCFunction_Check(f)) return ((PyCFunctionObject *)f)->m_ml;
    if (Py_IS_TYPE(f, &PyMethodDescr_Type) || Py_IS_TYPE(f, &PyClassMethodDescr_Type)) return ((PyMethodDescrObject *)f)->d_method;
    PyErr_SetString(PyExc_TypeError, "no PyMethodDef");
    return NULL;
}
static PyObject *flags(PyObject *m, PyObject *f) {
    PyMethodDef *d = def_of(f);
    return d ? Py_BuildValue("si", d->ml_name, d->ml_flags & ~METH_COEXIST) : NULL;
}
static struct { PyMethodDef *d; PyCFunction old; PyObject *to; } slot[32];
static int used;
static PyObject *tell(int i, PyObject *args) { /* steals args */
    if (!args) return NULL;
    PyObject *r = PyObject_CallObject(slot[i].to, args);
    Py_DECREF(args);
    return r;
}
static int find(int flag) { for (int i = used; i--;) if (slot[i].old && (slot[i].d->ml_flags & 0x28F) == flag) return i; return -1; }
static PyObject *none_(PyObject *s, PyObject *a) { return tell(find(METH_NOARGS), Py_BuildValue("(si)", "noargs", a == NULL)); }
static PyObject *one_(PyObject *s, PyObject *a) { return tell(find(METH_O), Py_BuildValue("(sO)", "one", a)); }
static PyObject *var_(PyObject *s, PyObject *a) { return tell(find(METH_VARARGS), Py_BuildValue("(sO)", "varargs", a)); }
static PyObject *varkw_(PyObject *s, PyObject *a, PyObject *k) { return tell(find(METH_VARARGS | METH_KEYWORDS), Py_BuildValue("(sOO)", "keywords", a, k ? k : Py_None)); }
static PyObject *fast_(PyObject *s, PyObject *const *a, Py_ssize_t n) { return tell(find(METH_FASTCALL), Py_BuildValue("(snO)", "fast", n, n ? a[0] : Py_None)); }
static PyObject *fastkw_(PyObject *s, PyObject *const *a, Py_ssize_t n, PyObject *k) {
    return tell(find(METH_FASTCALL | METH_KEYWORDS), Py_BuildValue("(snOO)", "fast keywords", n, n ? a[0] : Py_None, k ? k : Py_None));
}
static PyObject *replace(PyObject *m, PyObject *args) {
    PyObject *f, *to;
    if (!PyArg_ParseTuple(args, "OO", &f, &to)) return NULL;
    PyMethodDef *d = def_of(f);
    if (!d) return NULL;
    PyCFunction g;
    switch (d->ml_flags & 0x28F) {
    case METH_NOARGS: g = none_; break;
    case METH_O: g = one_; break;
    case METH_VARARGS: g = var_; break;
    case METH_VARARGS | METH_KEYWORDS: g = (PyCFunction)(void *)varkw_; break;
    case METH_FASTCALL: g = (PyCFunction)(void *)fast_; break;
    case METH_FASTCALL | METH_KEYWORDS: g = (PyCFunction)(void *)fastkw_; break;
    default: PyErr_SetString(PyExc_ValueError, "flags"); return NULL;
    }
    slot[used].d = d; slot[used].old = d->ml_meth; slot[used].to = Py_NewRef(to); used++;
    d->ml_meth = g;
    Py_RETURN_NONE;
}
static PyObject *restore(PyObject *m, PyObject *u) {
    while (used) { used--; slot[used].d->ml_meth = slot[used].old; slot[used].old = NULL; Py_CLEAR(slot[used].to); }
    Py_RETURN_NONE;
}
/* The function that is in `ml_meth`, called as its flags say. */
static PyObject *by_hand(PyObject *m, PyObject *args) {
    PyObject *f, *self, *a, *k = NULL, *r;
    if (!PyArg_ParseTuple(args, "OOO!|O!", &f, &self, &PyTuple_Type, &a, &PyDict_Type, &k)) return NULL;
    PyMethodDef *d = def_of(f);
    if (!d) return NULL;
    if (self == Py_None) self = PyCFunction_Check(f) ? PyCFunction_GET_SELF(f) : NULL;
    PyObject **v = ((PyTupleObject *)a)->ob_item;
    Py_ssize_t n = PyTuple_GET_SIZE(a);
    switch (d->ml_flags & 0x28F) {
    case METH_NOARGS: return d->ml_meth(self, NULL);
    case METH_O: return d->ml_meth(self, v[0]);
    case METH_VARARGS: return d->ml_meth(self, a);
    case METH_VARARGS | METH_KEYWORDS: return ((PyCFunctionWithKeywords)(void *)d->ml_meth)(self, a, k);
    case METH_FASTCALL: return ((_PyCFunctionFast)(void *)d->ml_meth)(self, v, n);
    case METH_FASTCALL | METH_KEYWORDS: {
        PyObject *all[8], *names = NULL, *key, *val;
        Py_ssize_t pos = 0, i = 0;
        for (; i < n; i++) all[i] = v[i];
        if (k) {
            names = PyTuple_New(PyDict_GET_SIZE(k));
            while (PyDict_Next(k, &pos, &key, &val)) { all[i] = val; PyTuple_SET_ITEM(names, i++ - n, Py_NewRef(key)); }
        }
        r = ((_PyCFunctionFastWithKeywords)(void *)d->ml_meth)(self, all, n, names);
        Py_XDECREF(names);
        return r;
    }
    }
    PyErr_SetString(PyExc_ValueError, "flags");
    return NULL;
}
static PyObject *own(PyObject *m, PyObject *a) { return Py_BuildValue("sO", "own", a); }
static PyMethodDef methods[] = {{"flags", flags, METH_O}, {"replace", replace, METH_VARARGS}, {"restore", restore, METH_NOARGS}, {"by_hand", by_hand, METH_VARARGS},
    {"own", own, METH_O}, {0}};
static struct PyModuleDef def = {PyModuleDef_HEAD_INIT, "replace", NULL, -1, methods};
PyMODINIT_FUNC PyInit_replace(void) { return PyModule_Create(&def); }
