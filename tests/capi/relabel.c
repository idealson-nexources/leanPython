/* Types written in C whose instances may change from one to another, or not: compatible_for_assignment. */
#include <Python.h>

typedef struct { PyObject_HEAD int value; } Small;
typedef struct { Small small; int more; } Large;

static int init(PyObject *self, PyObject *args, PyObject *kw) { ((Small *)self)->value = 7; return 0; }
static PyObject *value(PyObject *self, void *c) { return PyLong_FromLong(((Small *)self)->value); }
static PyGetSetDef getset[] = {{"value", value}, {0}};
static PyType_Slot plain[] = {{Py_tp_init, init}, {Py_tp_getset, getset}, {0}};
static PyType_Slot empty[] = {{0}};

static void own(PyObject *self) { PyTypeObject *t = Py_TYPE(self); t->tp_free(self); Py_DECREF(t); }
static PyType_Slot owned[] = {{Py_tp_dealloc, own}, {0}};

/* as in _testcapi: the class is changed by the finalizer */
static void finalize(PyObject *self) {
    PyObject *exc = PyErr_GetRaisedException(), *base = PyObject_GetAttrString((PyObject *)Py_TYPE(self), "base");
    if (!base || PyObject_SetAttrString(self, "__class__", base) < 0) PyErr_Print();
    else printf("finalized as %s\n", Py_TYPE(self)->tp_name);
    fflush(stdout);
    Py_XDECREF(base);
    PyErr_SetRaisedException(exc);
}
static PyType_Slot ends[] = {{Py_tp_finalize, finalize}, {0}};

/* what C sees of the bases */
static PyObject *seen(PyObject *m, PyObject *t) {
    PyTypeObject *x = (PyTypeObject *)t;
    return Py_BuildValue("OOOi", x->tp_base, x->tp_bases, x->tp_mro, x->tp_as_number && x->tp_as_number->nb_add ? 1 : 0);
}
static PyMethodDef methods[] = {{"seen", seen, METH_O}, {0}};

#define F (Py_TPFLAGS_DEFAULT | Py_TPFLAGS_BASETYPE)
static struct PyModuleDef def = {PyModuleDef_HEAD_INIT, "relabel", 0, -1, methods};

static PyObject *add(PyObject *m, const char *name, int size, PyType_Slot *slots, PyObject *base) {
    PyType_Spec spec = {name, size, 0, F, slots};
    PyObject *t = PyType_FromSpecWithBases(&spec, base);
    if (!t || PyModule_AddObjectRef(m, strchr(name, '.') + 1, t) < 0) return NULL;
    return t;
}

PyMODINIT_FUNC PyInit_relabel(void) {
    PyObject *m = PyModule_Create(&def), *a;
    if (!m || !(a = add(m, "relabel.A", sizeof(Small), plain, NULL))) return NULL;
    if (!add(m, "relabel.Other", sizeof(Small), plain, NULL)) return NULL;
    if (!add(m, "relabel.Same", sizeof(Small), empty, a)) return NULL;
    if (!add(m, "relabel.Same2", sizeof(Small), empty, a)) return NULL;
    if (!add(m, "relabel.Larger", sizeof(Large), empty, a)) return NULL;
    if (!add(m, "relabel.Own", sizeof(Small), owned, a)) return NULL;
    if (!add(m, "relabel.Ends", sizeof(Small), ends, a)) return NULL;
    return m;
}
