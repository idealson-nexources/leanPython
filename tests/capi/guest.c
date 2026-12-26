/* Objects of built-in types whose memory did not come from PyObject_Malloc: nobody may touch the words before them. */
#include <Python.h>
#include <stdlib.h>
#define G 8
#define X 0xABCDABCDABCDABCDull
#define WORDS {X, X, X, X, X, X, X, X}
/* made by the compiler */
static struct { size_t before[G]; PyFloatObject o; } sf = {WORDS, {PyObject_HEAD_INIT(&PyFloat_Type) 2.5}};
static struct { size_t before[G]; PyLongObject o; } si = {WORDS, {PyObject_HEAD_INIT(&PyLong_Type) {1 << 3, {777}}}};
static struct { size_t before[G]; PyComplexObject o; } sc = {WORDS, {PyObject_HEAD_INIT(&PyComplex_Type) {1.0, -2.0}}};
static struct { size_t before[G]; struct { PyVarObject b; Py_hash_t h; char s[8]; } o; } sb = {WORDS, {{PyObject_HEAD_INIT(&PyBytes_Type) 3}, -1, "abc"}};
static struct { size_t before[G]; struct { PyVarObject b; PyObject *it[3]; } o; } st = {WORDS, {{PyObject_HEAD_INIT(&PyTuple_Type) 3}, {(PyObject*)&sf.o, (PyObject*)&si.o, (PyObject*)&sb.o}}};
/* made by PyObject_Init, in the data of the module and in a block of malloc */
static struct { size_t before[G]; PyFloatObject o; } df = {WORDS};
static struct { size_t before[G]; PyASCIIObject o; char s[8]; } du = {WORDS};
static struct { size_t before[G]; struct { PyVarObject b; PyObject *it[2]; } o; } dt = {WORDS};
static PyObject *mf, *mi, *mt, *own;
static size_t *words[] = {sf.before, si.before, sc.before, sb.before, st.before, df.before, du.before, dt.before};
static PyObject *objs[13];

static PyObject *make(PyObject *m, PyObject *a)
{
    int n = 0;
    objs[n++] = (PyObject*)&sf.o; objs[n++] = (PyObject*)&si.o; objs[n++] = (PyObject*)&sc.o; objs[n++] = (PyObject*)&sb.o; objs[n++] = (PyObject*)&st.o;
    PyObject_Init((PyObject*)&df.o, &PyFloat_Type); df.o.ob_fval = 1.5; objs[n++] = (PyObject*)&df.o;
    PyObject_Init((PyObject*)&du.o, &PyUnicode_Type); du.o.length = 3; du.o.hash = -1; du.o.state.kind = 1; du.o.state.compact = 1; du.o.state.ascii = 1; strcpy(du.s, "xyz");
    objs[n++] = (PyObject*)&du.o;
    PyObject_InitVar(&dt.o.b, &PyTuple_Type, 2); dt.o.it[0] = Py_NewRef(Py_None); dt.o.it[1] = PyList_New(0); objs[n++] = (PyObject*)&dt.o;
    mf = PyObject_Init(malloc(sizeof(PyFloatObject)), &PyFloat_Type); ((PyFloatObject*)mf)->ob_fval = 0.1; objs[n++] = mf;
    mi = PyObject_Init(malloc(sizeof(PyLongObject)), &PyLong_Type); ((PyLongObject*)mi)->long_value.lv_tag = 1 << 3; ((PyLongObject*)mi)->long_value.ob_digit[0] = 4321; objs[n++] = mi;
    mt = (PyObject*)PyObject_InitVar(malloc(sizeof(PyTupleObject) + 8), &PyTuple_Type, 1); ((PyTupleObject*)mt)->ob_item[0] = Py_NewRef(mf); objs[n++] = mt;
    /* one of our own memory, as a control */
    own = PyObject_Init(PyObject_Malloc(sizeof(PyFloatObject)), &PyFloat_Type); ((PyFloatObject*)own)->ob_fval = 9.5; objs[n++] = own;
    return PyLong_FromLong(n);
}
static PyObject *get(PyObject *m, PyObject *a) { return Py_NewRef(objs[PyLong_AsLong(a)]); }
static PyObject *touched(PyObject *m, PyObject *a)
{
    int bad = 0;
    for (int i = 0; i < 8; i++) for (int j = 0; j < G; j++) bad += words[i][j] != X;
    return PyLong_FromLong(bad);
}
/* C code reads them with the functions, and changes them */
static PyObject *reads(PyObject *m, PyObject *a)
{
    Py_ssize_t n; const char *u = PyUnicode_AsUTF8AndSize((PyObject*)&du.o, &n);
    char *b; PyBytes_AsStringAndSize((PyObject*)&sb.o, &b, NULL);
    PyObject *slice = PyTuple_GetSlice((PyObject*)&st.o, 1, 3), *sum = PyNumber_Add((PyObject*)&sf.o, mf), *key = PyDict_New(), *l = PyList_New(0);
    PyDict_SetItem(key, (PyObject*)&du.o, (PyObject*)&si.o);
    for (int i = 0; i < 12; i++) PyList_Append(l, objs[i]);
    PyObject *sorted = PyObject_CallFunction((PyObject*)&PyFrozenSet_Type, "(N)", PyTuple_Pack(3, mf, &si.o, &du.o));
    return Py_BuildValue("snsldNNNNnNi", u, n, b, PyLong_AsLong((PyObject*)&si.o), PyFloat_AsDouble(mf), slice, sum, key, l, PyObject_Hash((PyObject*)&sb.o),
                         sorted, PyObject_RichCompareBool((PyObject*)&du.o, PyTuple_GET_ITEM(a, 0), Py_EQ));
}
static PyObject *call(PyObject *m, PyObject *f) { return PyObject_CallObject(f, (PyObject*)&st.o); }
static PyObject *change(PyObject *m, PyObject *a)
{
    sf.o.ob_fval = 3.5; si.o.long_value.ob_digit[0] = 778; sb.o.s[0] = 'X'; ((PyFloatObject*)mf)->ob_fval = 0.2; du.s[0] = 'Q'; du.o.hash = -1; sb.o.h = -1;
    Py_RETURN_NONE;
}
/* many references given and taken back */
static PyObject *many(PyObject *m, PyObject *a)
{
    for (int k = 0; k < 2000; k++) for (int i = 0; i < 12; i++) {
        PyObject *t = PyTuple_Pack(2, objs[i], objs[(i + k) % 12]), *r = PyObject_Repr(t);
        Py_XDECREF(r); Py_DECREF(t);
    }
    Py_RETURN_NONE;
}
static PyMethodDef meth[] = {{"make", make, METH_NOARGS}, {"get", get, METH_O}, {"touched", touched, METH_NOARGS}, {"read", reads, METH_VARARGS},
    {"call", call, METH_O}, {"change", change, METH_NOARGS}, {"many", many, METH_NOARGS}, {0}};
static struct PyModuleDef def = {PyModuleDef_HEAD_INIT, "guest", 0, -1, meth};
PyMODINIT_FUNC PyInit_guest(void) { return PyModule_Create(&def); }
