/* What Argument Clinic writes: arguments by vectorcall, parsers with names; and other private functions. */
#define PY_SSIZE_T_CLEAN
#define Py_BUILD_CORE_MODULE
#include <Python.h>
#include <marshal.h>

static PyObject *stack(PyObject *m, PyObject *const *a, Py_ssize_t n) {
    int i; const char *s = "-"; PyObject *o = Py_None;
    if (!_PyArg_ParseStack(a, n, "i|sO:stack", &i, &s, &o)) return NULL;
    return Py_BuildValue("isO", i, s, o);
}
static PyObject *unpack(PyObject *m, PyObject *const *a, Py_ssize_t n) {
    PyObject *x = Py_None, *y = Py_None, *z = Py_None;
    if (!_PyArg_UnpackStack(a, n, "unpack", 1, 3, &x, &y, &z)) return NULL;
    return Py_BuildValue("OOO", x, y, z);
}
static PyObject *count(PyObject *m, PyObject *const *a, Py_ssize_t n) {
    if (!_PyArg_CheckPositional("count", n, 2, 2)) return NULL;
    if (!PyUnicode_Check(a[1])) { _PyArg_BadArgument("count", "argument 2", "str", a[1]); return NULL; }
    Py_RETURN_NONE;
}
static PyObject *old(PyObject *m, PyObject *const *a, Py_ssize_t n, PyObject *k) {
    static const char * const names[] = {"", "two", "three", NULL};
    static _PyArg_Parser p = {.keywords = names, .format = "i|i$O:old"};
    int i, j = -1; PyObject *o = Py_None;
    if (!_PyArg_ParseStackAndKeywords(a, n, k, &p, &i, &j, &o)) return NULL;
    return Py_BuildValue("iiO", i, j, o);
}
/* f(a, b, /, c, d=-, *, e, f=-) */
static PyObject *clinic(PyObject *m, PyObject *const *a, Py_ssize_t n, PyObject *k) {
    static const char * const names[] = {"", "", "c", "d", "e", "f", NULL};
    static _PyArg_Parser p = {.keywords = names, .fname = "clinic"};
    PyObject *buf[6];
    Py_ssize_t left = n + (k ? PyTuple_GET_SIZE(k) : 0) - 4;
    a = _PyArg_UnpackKeywords(a, n, NULL, k, &p, 3, 4, 1, buf);
    if (!a) return NULL;
    PyObject *r = PyTuple_New(6);
    for (int i = 0; i < 6; i++) PyTuple_SET_ITEM(r, i, Py_NewRef(i < 3 || i == 4 || (left > 0 && a[i]) || (i == 3 && a[i]) ? a[i] : Py_None));
    return r;
}
/* the same with a dict: f(a, b=-) */
static PyObject *dict(PyObject *m, PyObject *a, PyObject *k) {
    static const char * const names[] = {"a", "b", NULL};
    static _PyArg_Parser p = {.keywords = names, .fname = "dict"};
    PyObject *buf[2] = {NULL, NULL}, *const *r;
    r = _PyArg_UnpackKeywords(_PyTuple_CAST(a)->ob_item, PyTuple_GET_SIZE(a), k, NULL, &p, 1, 2, 0, buf);
    if (!r) return NULL;
    return Py_BuildValue("OO", r[0], PyTuple_GET_SIZE(a) == 2 || buf[1] ? r[1] : Py_None);
}
/* f(a, *args, b=-) */
static PyObject *vararg(PyObject *m, PyObject *const *a, Py_ssize_t n, PyObject *k) {
    static const char * const names[] = {"a", "b", NULL};
    static _PyArg_Parser p = {.keywords = names, .fname = "vararg"};
    PyObject *buf[3];
    a = _PyArg_UnpackKeywordsWithVararg(a, n, NULL, k, &p, 1, 1, 0, 1, buf);
    if (!a) return NULL;
    return Py_BuildValue("ONO", a[0], a[1], a[2] ? a[2] : Py_None);
}
static PyObject *none(PyObject *m, PyObject *a, PyObject *k) {
    if (!_PyArg_NoKeywords("none", k) || !_PyArg_NoPositional("none", a)) return NULL;
    Py_RETURN_NONE;
}
static PyObject *cause(PyObject *m, PyObject *o) {
    PyErr_SetString(PyExc_KeyError, "first");
    return _PyErr_FormatFromCause(PyExc_ValueError, "after %R", o);
}
static PyObject *chain(PyObject *m, PyObject *o) {
    PyErr_SetString(PyExc_ValueError, "second");
    _PyErr_ChainExceptions1(Py_NewRef(o));
    return NULL;
}
static PyObject *key(PyObject *m, PyObject *o) { _PyErr_SetKeyError(o); return NULL; }
static PyObject *name(PyObject *m, PyObject *o) { return _PyObject_FunctionStr(o); }
static PyObject *lost(PyObject *m, PyObject *o) {
    PyErr_SetString(PyExc_ValueError, "lost"); _PyErr_WriteUnraisableMsg("in a test", o); Py_RETURN_NONE;
}
static PyObject *ordered(PyObject *m, PyObject *o) {
    PyObject *d = PyODict_New();
    if (!d || PyODict_SetItem(d, o, Py_True) < 0 || PyODict_SetItem(d, Py_None, o) < 0 || PyODict_DelItem(d, o) < 0) return NULL;
    return Py_BuildValue("Ni", d, PyODict_CheckExact(d));
}
static PyObject *files(PyObject *m, PyObject *o) {
    FILE *f = tmpfile();
    PyMarshal_WriteLongToFile(-5, f, 4);
    PyMarshal_WriteObjectToFile(o, f, 4);
    PyMarshal_WriteObjectToFile(Py_True, f, 4);
    rewind(f);
    long n = PyMarshal_ReadLongFromFile(f);
    PyObject *a = PyMarshal_ReadObjectFromFile(f), *b = PyMarshal_ReadLastObjectFromFile(f);
    int c = PyMarshal_ReadShortFromFile(f);
    PyObject *e = PyErr_GetRaisedException();
    fclose(f);
    return Py_BuildValue("lNNiN", n, a, b, c, e);
}
#define K METH_FASTCALL | METH_KEYWORDS
static PyMethodDef M[] = {{"stack", (PyCFunction)stack, METH_FASTCALL}, {"unpack", (PyCFunction)unpack, METH_FASTCALL}, {"count", (PyCFunction)count, METH_FASTCALL},
    {"old", (PyCFunction)old, K}, {"clinic", (PyCFunction)clinic, K}, {"vararg", (PyCFunction)vararg, K}, {"dict", (PyCFunction)dict, METH_VARARGS | METH_KEYWORDS},
    {"none", (PyCFunction)none, METH_VARARGS | METH_KEYWORDS}, {"cause", cause, METH_O}, {"chain", chain, METH_O}, {"key", key, METH_O}, {"name", name, METH_O},
    {"lost", lost, METH_O}, {"ordered", ordered, METH_O}, {"files", files, METH_O}, {NULL}};
static struct PyModuleDef D = {PyModuleDef_HEAD_INIT, "third", NULL, 0, M};
PyMODINIT_FUNC PyInit_third(void) { return PyModuleDef_Init(&D); }
