/* Arguments, values, messages, errors, a module made in one step. */
#define PY_SSIZE_T_CLEAN
#include <Python.h>
#include <float.h>

/* parse(format, args) -> what was parsed, printed as text: one conversion per call */
static PyObject *ints(PyObject *m, PyObject *a) {
    unsigned char b; short h; int i; long l; long long L; Py_ssize_t n; unsigned int I = 0; unsigned long k = 0;
    if (!PyArg_ParseTuple(a, "bhilLn|Ik:ints", &b, &h, &i, &l, &L, &n, &I, &k)) return NULL;
    return Py_BuildValue("(bhilLnIk)", b, h, i, l, L, n, I, k);
}
static PyObject *floats(PyObject *m, PyObject *a) {
    float f; double d; Py_complex c;
    if (!PyArg_ParseTuple(a, "fdD", &f, &d, &c)) return NULL;
    return Py_BuildValue("[fdD]", f, d, &c);
}
static PyObject *texts(PyObject *m, PyObject *a) {
    const char *s, *z, *y; Py_ssize_t ns, ny; PyObject *u;
    if (!PyArg_ParseTuple(a, "s#zy#U", &s, &ns, &z, &y, &ny, &u)) return NULL;
    return Py_BuildValue("{s:s#,s:z,s:y#,s:O}", "s", s, ns, "z", z, "y", y, ny, "u", u);
}
static PyObject *nested(PyObject *m, PyObject *a) {
    int x, y, z; PyObject *o, *l;
    if (!PyArg_ParseTuple(a, "(i(ii))OO!;nested wants ((x, (y, z)), object, list)", &x, &y, &z, &o, &PyList_Type, &l)) return NULL;
    return Py_BuildValue("i(ii)OO", x, y, z, o, l);
}
static int conv(PyObject *o, void *p) {
    if (o == Py_None) { PyErr_SetString(PyExc_KeyError, "none is refused"); return 0; }
    *(PyObject **)p = o; return 1;
}
static PyObject *converted(PyObject *m, PyObject *a) {
    PyObject *o; int p, c;
    if (!PyArg_ParseTuple(a, "O&pC", conv, &o, &p, &c)) return NULL;
    return Py_BuildValue("OiC", o, p, c);
}
static PyObject *kw(PyObject *m, PyObject *a, PyObject *k) {
    static char *names[] = {"", "two", "three", "four", NULL};
    int one, two = -2, three = -3; const char *four = "none";
    if (!PyArg_ParseTupleAndKeywords(a, k, "i|ii$s:kw", names, &one, &two, &three, &four)) return NULL;
    return Py_BuildValue("iiis", one, two, three, four);
}
static PyObject *unpack(PyObject *m, PyObject *a) {
    PyObject *x, *y = Py_None;
    if (!PyArg_UnpackTuple(a, "unpack", 1, 2, &x, &y)) return NULL;
    return PyTuple_Pack(2, y, x);
}
static PyObject *format(PyObject *m, PyObject *a) {
    PyObject *o;
    if (!PyArg_ParseTuple(a, "O", &o)) return NULL;
    return PyUnicode_FromFormat("%d|%5d|%-5d|%05i|%u|%x|%X|%ld|%zd|%lld|%c|%s|%.3s|%10s|%-10s|%%|%R|%S|%A|%U|%V|%.5d",
        -42, 42, 42, -42, 42u, 255, 255, -1L, (Py_ssize_t)-7, 1LL << 40, 0x20ac, "text", "abcdef", "right", "left",
        o, o, o, PyTuple_GET_ITEM(PyTuple_Pack(1, o), 0) == o && PyUnicode_Check(o) ? o : ((PyObject *)PyUnicode_FromFormat("no text")), NULL, "other", 12);
}
static PyObject *fail(PyObject *m, PyObject *o) {
    return PyErr_Format(PyExc_ValueError, "bad %s: %R (%d)", "value", o, 3);
}
static PyObject *null(PyObject *m, PyObject *o) { return NULL; }
static PyObject *both(PyObject *m, PyObject *o) { PyErr_SetString(PyExc_ValueError, "left behind"); Py_RETURN_NONE; }
static PyObject *fast(PyObject *m, PyObject *const *args, Py_ssize_t n) {
    long s = 0;
    for (Py_ssize_t i = 0; i < n; i++) { long x = PyLong_AsLong(args[i]); if (x == -1 && PyErr_Occurred()) return NULL; s += x; }
    return PyLong_FromLong(s);
}
static PyObject *fastkw(PyObject *m, PyObject *const *args, Py_ssize_t n, PyObject *names) {
    PyObject *o = names ? PyTuple_GET_ITEM(names, 0) : Py_None;
    return Py_BuildValue("nOO", n, o, names ? args[n] : Py_None);
}
static PyObject *swallow(PyObject *m, PyObject *a) {
    if (!PyArg_ParseTuple(a, "i:swallow", &(int){0}) && PyErr_ExceptionMatches(PyExc_TypeError)) { PyErr_Clear(); return Py_BuildValue("s", "cleared"); }
    Py_RETURN_TRUE;
}
static PyObject *macros(PyObject *m, PyObject *a) {
    PyObject *t, *l, *b, *s; double d;
    if (!PyArg_ParseTuple(a, "O!O!SUd", &PyTuple_Type, &t, &PyList_Type, &l, &b, &s, &d)) return NULL;
    PyObject *f = Py_BuildValue("d", d);
    return Py_BuildValue("nnnnCNis#", PyTuple_GET_SIZE(t), PyList_GET_SIZE(l), PyBytes_GET_SIZE(b), PyUnicode_GET_LENGTH(s),
        (int)PyUnicode_READ_CHAR(s, 0), f, PyFloat_AS_DOUBLE(f) == d, PyBytes_AS_STRING(b), PyBytes_GET_SIZE(b));
}
static PyObject *append(PyObject *m, PyObject *a) {
    /* writes into the list itself */
    PyObject *l, *x;
    if (!PyArg_ParseTuple(a, "O!O", &PyList_Type, &l, &x)) return NULL;
    PyObject *old = PyList_GET_ITEM(l, 0);
    Py_INCREF(x);
    PyList_SET_ITEM(l, 0, x);
    return old;
}
static PyMethodDef M[] = {
    {"ints", ints, METH_VARARGS, "ints($module, *args)\n--\n\nIntegers."}, {"floats", floats, METH_VARARGS, "No signature."}, {"texts", texts, METH_VARARGS},
    {"nested", nested, METH_VARARGS}, {"converted", converted, METH_VARARGS}, {"kw", (PyCFunction)(void (*)(void))kw, METH_VARARGS | METH_KEYWORDS},
    {"unpack", unpack, METH_VARARGS}, {"format", format, METH_VARARGS}, {"fail", fail, METH_O}, {"null", null, METH_NOARGS}, {"both", both, METH_NOARGS},
    {"fast", (PyCFunction)(void (*)(void))fast, METH_FASTCALL}, {"fastkw", (PyCFunction)(void (*)(void))fastkw, METH_FASTCALL | METH_KEYWORDS},
    {"swallow", swallow, METH_VARARGS}, {"macros", macros, METH_VARARGS}, {"append", append, METH_VARARGS}, {NULL}};
static struct PyModuleDef D = {PyModuleDef_HEAD_INIT, "first", "The first module.", -1, M};
PyMODINIT_FUNC PyInit_first(void) {
    PyObject *m = PyModule_Create(&D);
    if (!m) return NULL;
    PyModule_AddIntConstant(m, "ANSWER", 42);
    PyModule_AddStringConstant(m, "TEXT", "h\xc3\xa9");
    PyModule_AddObject(m, "BIG", Py_BuildValue("K", ~0ULL));
    PyModule_AddObjectRef(m, "Error", PyExc_LookupError);
    return m;
}
