/* Types derived from built-in ones: the value that C code reads and writes in the object is the one that the interpreter sees (scalars of NumPy). */
#define PY_SSIZE_T_CLEAN
#include <Python.h>
#include <datetime.h>
#include <stddef.h>

typedef struct { PyFloatObject base; int more; } Float;
typedef struct { PyUnicodeObject base; void *more; } Str;
#define TYPE(N, B) static PyTypeObject N = { PyVarObject_HEAD_INIT(NULL, 0) .tp_name = "derived." #N, .tp_basicsize = B, .tp_flags = Py_TPFLAGS_DEFAULT | Py_TPFLAGS_BASETYPE };
TYPE(Other, sizeof(PyObject))
TYPE(F, sizeof(Float))
TYPE(FO, sizeof(PyFloatObject))
TYPE(C, sizeof(PyComplexObject))
TYPE(I, 0)
TYPE(S, sizeof(Str))
TYPE(B, 0)
TYPE(T, 0)
TYPE(L, sizeof(PyListObject) + 8)
TYPE(D, sizeof(PyDictObject) + 8)
TYPE(Z, sizeof(PySetObject) + 8)
TYPE(Day, sizeof(PyDateTime_DateTime) + 8)

/* What the macros and the structures say of the object. */
static PyObject *look(PyObject *m, PyObject *o) {
    if (PyFloat_Check(o)) return PyFloat_FromDouble(PyFloat_AS_DOUBLE(o));
    if (PyComplex_Check(o)) return Py_BuildValue("dd", ((PyComplexObject *)o)->cval.real, ((PyComplexObject *)o)->cval.imag);
    if (PyLong_Check(o)) return Py_BuildValue("inI", (int)(((PyLongObject *)o)->long_value.lv_tag & 3), (Py_ssize_t)(((PyLongObject *)o)->long_value.lv_tag >> 3), ((PyLongObject *)o)->long_value.ob_digit[0]);
    if (PyUnicode_Check(o)) {
        Py_ssize_t n = PyUnicode_GET_LENGTH(o), size;
        const char *u = PyUnicode_AsUTF8AndSize(o, &size);
        return Py_BuildValue("niiKs#", n, (int)PyUnicode_KIND(o), PyUnicode_IS_ASCII(o) != 0, n ? (unsigned long long)PyUnicode_READ_CHAR(o, n - 1) : 0ULL, u, size);
    }
    if (PyBytes_Check(o)) return Py_BuildValue("ny#i", PyBytes_GET_SIZE(o), PyBytes_AS_STRING(o), PyBytes_GET_SIZE(o), PyBytes_AS_STRING(o)[PyBytes_GET_SIZE(o)]);
    if (PyTuple_Check(o)) return Py_BuildValue("nO", PyTuple_GET_SIZE(o), PyTuple_GET_SIZE(o) ? PyTuple_GET_ITEM(o, PyTuple_GET_SIZE(o) - 1) : Py_None);
    if (PyList_Check(o)) return Py_BuildValue("nO", PyList_GET_SIZE(o), PyList_GET_SIZE(o) ? PyList_GET_ITEM(o, PyList_GET_SIZE(o) - 1) : Py_None);
    if (PyDict_Check(o)) return PyLong_FromSsize_t(PyDict_GET_SIZE(o));
    if (PyAnySet_Check(o)) return PyLong_FromSsize_t(PySet_GET_SIZE(o));
    if (PyDateTime_Check(o)) return Py_BuildValue("iiiiO", PyDateTime_GET_YEAR(o), PyDateTime_GET_MONTH(o), PyDateTime_GET_DAY(o), PyDateTime_DATE_GET_HOUR(o), PyDateTime_DATE_GET_TZINFO(o));
    Py_RETURN_NONE;
}
/* An instance made without `tp_new`, filled here. */
static PyObject *make(PyObject *m, PyObject *a) {
    PyTypeObject *t; PyObject *x;
    if (!PyArg_ParseTuple(a, "O!O", &PyType_Type, &t, &x)) return NULL;
    if (PyType_IsSubtype(t, &PyFloat_Type)) {
        PyObject *o = t->tp_alloc(t, 0);
        if (o) ((PyFloatObject *)o)->ob_fval = PyFloat_AsDouble(x);
        return o;
    }
    if (PyType_IsSubtype(t, &PyComplex_Type)) {
        PyObject *o = t->tp_alloc(t, 0);
        if (o) ((PyComplexObject *)o)->cval = PyComplex_AsCComplex(x);
        return o;
    }
    if (PyType_IsSubtype(t, &PyBytes_Type)) {
        PyObject *o = t->tp_alloc(t, PyBytes_GET_SIZE(x));
        if (o) { ((PyBytesObject *)o)->ob_shash = -1; memcpy(PyBytes_AS_STRING(o), PyBytes_AS_STRING(x), PyBytes_GET_SIZE(x)); }
        return o;
    }
    if (PyType_IsSubtype(t, &PyTuple_Type)) {
        PyObject *o = t->tp_alloc(t, PyTuple_GET_SIZE(x));
        for (Py_ssize_t i = 0; o && i < PyTuple_GET_SIZE(x); i++) PyTuple_SET_ITEM(o, i, Py_NewRef(PyTuple_GET_ITEM(x, i)));
        return o;
    }
    PyErr_SetString(PyExc_TypeError, "no such type");
    return NULL;
}
/* As NumPy: the base makes the object, then the value is written again. */
static PyObject *twice(PyObject *m, PyObject *a) {
    PyTypeObject *t; double d;
    if (!PyArg_ParseTuple(a, "O!d", &PyType_Type, &t, &d)) return NULL;
    PyObject *args = Py_BuildValue("(d)", d), *o = PyFloat_Type.tp_new(t, args, NULL);
    Py_DECREF(args);
    if (o) ((PyFloatObject *)o)->ob_fval = 2 * d;
    return o;
}
static PyMethodDef methods[] = { {"look", look, METH_O}, {"make", make, METH_VARARGS}, {"twice", twice, METH_VARARGS}, {0} };
static PyModuleDef def = { PyModuleDef_HEAD_INIT, "derived", 0, -1, methods };
PyMODINIT_FUNC PyInit_derived(void) {
    PyDateTime_IMPORT;
    PyObject *m = PyModule_Create(&def);
    if (!m || PyType_Ready(&Other) < 0) return NULL;
    FO.tp_bases = PyTuple_Pack(2, &PyFloat_Type, &Other);
    struct { PyTypeObject *t, *b; } all[] = { {&F, &PyFloat_Type}, {&FO, &PyFloat_Type}, {&C, &PyComplex_Type}, {&I, &PyLong_Type}, {&S, &PyUnicode_Type}, {&B, &PyBytes_Type},
        {&T, &PyTuple_Type}, {&L, &PyList_Type}, {&D, &PyDict_Type}, {&Z, &PySet_Type}, {&Day, PyDateTimeAPI->DateTimeType} };
    for (size_t i = 0; i < sizeof all / sizeof *all; i++) {
        all[i].t->tp_base = all[i].b;
        if (PyType_Ready(all[i].t) < 0 || PyModule_AddObjectRef(m, strrchr(all[i].t->tp_name, '.') + 1, (PyObject *)all[i].t) < 0) return NULL;
    }
    return m;
}
