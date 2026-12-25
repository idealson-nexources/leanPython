/* Dicts merged while their keys are compared, sizes without room, the older functions of texts, classes derived from OrderedDict, SIGINT seen by C code */
#define PY_SSIZE_T_CLEAN
#include <Python.h>
#undef PyUnicode_AsDecodedObject
extern PyObject *PyUnicode_AsDecodedObject(PyObject *, const char *, const char *);
extern PyObject *PyUnicode_AsDecodedUnicode(PyObject *, const char *, const char *);
extern PyObject *PyUnicode_AsEncodedObject(PyObject *, const char *, const char *);
extern PyObject *PyUnicode_AsEncodedUnicode(PyObject *, const char *, const char *);

static PyObject *merge(PyObject *m, PyObject *args) {
    PyObject *a, *b; int how;
    if (!PyArg_ParseTuple(args, "OOi", &a, &b, &how)) return NULL;
    int r = how == 2 ? _PyDict_MergeEx(a, b, 2) : PyDict_Merge(a, b, how);
    return r < 0 ? NULL : PyLong_FromLong(r);
}
static PyObject *resize(PyObject *m, PyObject *args) {
    Py_ssize_t n;
    if (!PyArg_ParseTuple(args, "n", &n)) return NULL;
    PyObject *b = PyBytes_FromStringAndSize("abcdef", 6);
    int r = _PyBytes_Resize(&b, n);
    if (r < 0) { if (b) return PyErr_Format(PyExc_AssertionError, "not cleared"); return NULL; }
    return b;
}
static PyObject *text(PyObject *m, PyObject *args) {
    PyObject *s; int which; const char *enc;
    if (!PyArg_ParseTuple(args, "iOz", &which, &s, &enc)) return NULL;
    switch (which) {
    case 0: return PyUnicode_AsDecodedObject(s, enc, NULL);
    case 1: return PyUnicode_AsDecodedUnicode(s, enc, NULL);
    case 2: return PyUnicode_AsEncodedObject(s, enc, NULL);
    default: return PyUnicode_AsEncodedUnicode(s, enc, NULL);
    }
}
static PyObject *odict(PyObject *m, PyObject *args) {
    PyObject *o, *k, *v = NULL;
    if (!PyArg_ParseTuple(args, "OO|O", &o, &k, &v)) return NULL;
    if ((v ? PyODict_SetItem(o, k, v) : PyODict_DelItem(o, k)) < 0) return NULL;
    Py_RETURN_NONE;
}
static PyObject *interrupted(PyObject *m, PyObject *none) {
    PyErr_SetInterrupt();
    int a = PyOS_InterruptOccurred(), b = PyOS_InterruptOccurred();
    return Py_BuildValue("ii", a, b);
}
static PyMethodDef methods[] = {{"odict", odict, METH_VARARGS}, {"interrupted", interrupted, METH_NOARGS}, {"merge", merge, METH_VARARGS}, {"resize", resize, METH_VARARGS}, {"text", text, METH_VARARGS}, {NULL}};
static struct PyModuleDef def = {PyModuleDef_HEAD_INIT, "merge", NULL, -1, methods};
PyMODINIT_FUNC PyInit_merge(void) { return PyModule_Create(&def); }
