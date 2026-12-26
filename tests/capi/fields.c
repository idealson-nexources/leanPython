/* What macros and inline functions of the headers read in blocks of functions and methods. pybind11 looks so for the function that it gives one more signature. */
#include <Python.h>

typedef struct { PyObject_HEAD int n; } Rec;
static void rec_free(PyObject *o) { PyTypeObject *t = Py_TYPE(o); PyObject_Free(o); Py_DECREF(t); }
static PyType_Slot slots[] = {{Py_tp_dealloc, rec_free}, {0}};
static PyType_Spec spec = {"fields.Rec", sizeof(Rec), 0, Py_TPFLAGS_DEFAULT, slots};
static PyTypeObject *rec;
static PyObject *call(PyObject *s, PyObject *const *a, Py_ssize_t n, PyObject *k) { return PyLong_FromLong(((Rec *)s)->n); }
static PyMethodDef def = {"call", (PyCFunction)(void (*)(void))call, METH_FASTCALL | METH_KEYWORDS};
static PyObject *make(PyObject *m, PyObject *n) {
    Rec *r = PyObject_New(Rec, rec); if (!r) return NULL;
    r->n = PyLong_AsLong(n);
    PyObject *f = PyCFunction_NewEx(&def, (PyObject *)r, m); Py_DECREF(r); return f;
}
static PyObject *method(PyObject *m, PyObject *f) { return PyInstanceMethod_New(f); }
static PyObject *or_none(PyObject *o) { return Py_NewRef(o ? o : Py_None); }
static PyObject *look(PyObject *m, PyObject *o) {
    if (PyInstanceMethod_Check(o)) return Py_BuildValue("sOO", "instance", PyInstanceMethod_GET_FUNCTION(o), PyInstanceMethod_Function(o));
    if (PyMethod_Check(o)) return Py_BuildValue("sOO", "method", PyMethod_GET_FUNCTION(o), PyMethod_GET_SELF(o));
    if (PyCFunction_Check(o)) {
        PyObject *s = PyCFunction_GET_SELF(o);
        return Py_BuildValue("ssii", "C", s ? Py_TYPE(s)->tp_name : "none", s && Py_IS_TYPE(s, rec) ? ((Rec *)s)->n : -1, PyCFunction_GET_FLAGS(o) == def.ml_flags);
    }
    if (PyFunction_Check(o)) {
        // first, whatever the order in which the compiler evaluates arguments: the field has a tuple until the dict is asked for
        PyObject *ann = or_none(PyFunction_GetAnnotations(o));
        return Py_BuildValue("sNNNNN", "function", or_none(PyFunction_GET_MODULE(o)), or_none(PyFunction_GET_DEFAULTS(o)), or_none(PyFunction_GET_KW_DEFAULTS(o)),
        or_none(PyFunction_GET_ANNOTATIONS(o)), ann);
    }
    Py_RETURN_NONE;
}
static PyMethodDef methods[] = {{"make", make, METH_O}, {"method", method, METH_O}, {"look", look, METH_O}, {0}};
static struct PyModuleDef mod = {PyModuleDef_HEAD_INIT, "fields", 0, -1, methods};
PyMODINIT_FUNC PyInit_fields(void) { rec = (PyTypeObject *)PyType_FromSpec(&spec); return rec ? PyModule_Create(&mod) : NULL; }
