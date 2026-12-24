/* C code that calls its own types and methods through the API, as most extensions do: what is done from C to C must be what CPython does. */
#define PY_SSIZE_T_CLEAN
#include <Python.h>
#include <pthread.h>
#include <stddef.h>

typedef struct { PyObject_HEAD PyObject *value; PyObject *weak; } Box;
static int freed, inits;

static PyObject *box_new(PyTypeObject *t, PyObject *a, PyObject *k) { return t->tp_alloc(t, 0); }
static int box_init(Box *b, PyObject *a, PyObject *k) {
    static char *names[] = {"value", NULL};
    PyObject *v = Py_None;
    inits++;
    if (!PyArg_ParseTupleAndKeywords(a, k, "|O", names, &v)) return -1;
    Py_XSETREF(b->value, Py_NewRef(v));
    return 0;
}
static int box_traverse(Box *b, visitproc visit, void *arg) { Py_VISIT(b->value); return 0; }
static int box_clear(Box *b) { Py_CLEAR(b->value); return 0; }
static void box_free(Box *b) {
    PyObject_GC_UnTrack(b);
    if (b->weak) PyObject_ClearWeakRefs((PyObject *)b);
    freed++; box_clear(b); Py_TYPE(b)->tp_free(b);
}
static PyObject *box_get(Box *b, PyObject *none) { return Py_NewRef(b->value ? b->value : Py_None); }
static PyObject *box_one(Box *b, PyObject *o) { return PyTuple_Pack(2, b->value ? b->value : Py_None, o); }
static PyObject *box_many(Box *b, PyObject *a) { return Py_NewRef(a); }
static PyObject *box_kw(Box *b, PyObject *a, PyObject *k) { return Py_BuildValue("OO", a, k ? k : Py_None); }
static PyObject *box_fast(Box *b, PyObject *const *a, Py_ssize_t n) {
    PyObject *t = PyTuple_New(n);
    for (Py_ssize_t i = 0; i < n; i++) PyTuple_SET_ITEM(t, i, Py_NewRef(a[i]));
    return t;
}
static PyObject *box_fastkw(Box *b, PyObject *const *a, Py_ssize_t n, PyObject *names) { return Py_BuildValue("nO", n, names ? names : Py_None); }
static PyObject *box_cls(PyObject *c, PyObject *none) { return Py_NewRef(c); }
static PyObject *box_stat(PyObject *none, PyObject *o) { return Py_BuildValue("iO", none == NULL, o); }
static PyObject *box_null(Box *b, PyObject *none) { return NULL; }
static PyObject *box_both(Box *b, PyObject *none) { PyErr_SetString(PyExc_KeyError, "left"); return PyLong_FromLong(1); }
static PyMethodDef box_methods[] = {
    {"get", (PyCFunction)box_get, METH_NOARGS, "value"}, {"one", (PyCFunction)box_one, METH_O}, {"many", (PyCFunction)box_many, METH_VARARGS},
    {"kw", (PyCFunction)box_kw, METH_VARARGS | METH_KEYWORDS}, {"fast", (PyCFunction)box_fast, METH_FASTCALL},
    {"fastkw", (PyCFunction)box_fastkw, METH_FASTCALL | METH_KEYWORDS}, {"cls", (PyCFunction)box_cls, METH_NOARGS | METH_CLASS},
    {"stat", (PyCFunction)box_stat, METH_O | METH_STATIC}, {"null", (PyCFunction)box_null, METH_NOARGS}, {"both", (PyCFunction)box_both, METH_NOARGS}, {NULL}};
static PyTypeObject BoxType = {PyVarObject_HEAD_INIT(NULL, 0) .tp_name = "direct.Box", .tp_basicsize = sizeof(Box), .tp_flags = Py_TPFLAGS_DEFAULT | Py_TPFLAGS_BASETYPE | Py_TPFLAGS_HAVE_GC,
    .tp_new = box_new, .tp_init = (initproc)box_init, .tp_dealloc = (destructor)box_free, .tp_traverse = (traverseproc)box_traverse, .tp_clear = (inquiry)box_clear,
    .tp_methods = box_methods, .tp_weaklistoffset = offsetof(Box, weak)};

/* The same as a heap type, whose slots may change. */
static PyType_Slot heap_slots[] = {{Py_tp_new, box_new}, {Py_tp_init, box_init}, {Py_tp_dealloc, NULL}, {Py_tp_traverse, box_traverse}, {Py_tp_clear, box_clear}, {Py_tp_methods, box_methods}, {0, NULL}};
static void heap_free(Box *b) { PyTypeObject *t = Py_TYPE(b); PyObject_GC_UnTrack(b); freed++; box_clear(b); t->tp_free(b); Py_DECREF(t); }
static PyType_Spec heap_spec = {"direct.Heap", sizeof(Box), 0, Py_TPFLAGS_DEFAULT | Py_TPFLAGS_BASETYPE | Py_TPFLAGS_HAVE_GC, heap_slots};

/* A constructor that calls itself without end. */
static int deep_init(PyObject *self, PyObject *a, PyObject *k) {
    PyObject *r = PyObject_CallFunctionObjArgs((PyObject *)Py_TYPE(self), NULL);
    if (!r) return -1;
    Py_DECREF(r); return 0;
}
static PyObject *deep_call(PyObject *self, PyObject *a, PyObject *k) { return PyObject_CallNoArgs(self); }
static PyObject *deep_down(PyObject *self, PyObject *none) { return PyObject_CallMethod(self, "down", NULL); }
static PyMethodDef deep_methods[] = {{"down", deep_down, METH_NOARGS}, {NULL}};
static PyTypeObject DeepType = {PyVarObject_HEAD_INIT(NULL, 0) .tp_name = "direct.Deep", .tp_basicsize = sizeof(PyObject), .tp_flags = Py_TPFLAGS_DEFAULT, .tp_new = PyType_GenericNew, .tp_init = deep_init};
static PyTypeObject CallsType = {PyVarObject_HEAD_INIT(NULL, 0) .tp_name = "direct.Calls", .tp_basicsize = sizeof(PyObject), .tp_flags = Py_TPFLAGS_DEFAULT, .tp_new = PyType_GenericNew, .tp_call = deep_call, .tp_methods = deep_methods};

/* Constructors that do not keep their word. */
static PyObject *bad_new(PyTypeObject *t, PyObject *a, PyObject *k) {
    long how = PyTuple_GET_SIZE(a) ? PyLong_AsLong(PyTuple_GET_ITEM(a, 0)) : -1;
    if (how == 0) return NULL;
    if (how == 1) { PyErr_SetString(PyExc_ValueError, "from new"); return t->tp_alloc(t, 0); }
    if (how == 2) return PyLong_FromLong(12345);
    if (how == 3) { PyErr_SetString(PyExc_ValueError, "only"); return NULL; }
    if (how == 6) return PyObject_CallNoArgs((PyObject *)&BoxType);
    return t->tp_alloc(t, 0);
}
static int bad_init(PyObject *self, PyObject *a, PyObject *k) {
    long how = PyTuple_GET_SIZE(a) ? PyLong_AsLong(PyTuple_GET_ITEM(a, 0)) : -1;
    inits++;
    if (how == 4) return -1;
    if (how == 5) PyErr_SetString(PyExc_ValueError, "from init");
    return 0;
}
static PyTypeObject BadType = {PyVarObject_HEAD_INIT(NULL, 0) .tp_name = "direct.Bad", .tp_basicsize = sizeof(PyObject), .tp_flags = Py_TPFLAGS_DEFAULT, .tp_new = bad_new, .tp_init = bad_init};
/* Slots of built-in classes. */
static PyTypeObject PlainType = {PyVarObject_HEAD_INIT(NULL, 0) .tp_name = "direct.Plain", .tp_basicsize = sizeof(PyObject), .tp_flags = Py_TPFLAGS_DEFAULT, .tp_new = PyType_GenericNew};
static PyTypeObject BareType = {PyVarObject_HEAD_INIT(NULL, 0) .tp_name = "direct.Bare", .tp_basicsize = sizeof(PyObject), .tp_flags = Py_TPFLAGS_DEFAULT};
static PyTypeObject SubListType = {PyVarObject_HEAD_INIT(NULL, 0) .tp_name = "direct.SubList", .tp_basicsize = sizeof(PyListObject), .tp_flags = Py_TPFLAGS_DEFAULT | Py_TPFLAGS_BASETYPE};

/* Calls */
static PyObject *objs(PyObject *m, PyObject *a) {
    PyObject *x[9] = {0};
    for (Py_ssize_t i = 0; i < PyTuple_GET_SIZE(a) && i < 9; i++) x[i] = PyTuple_GET_ITEM(a, i);
    return PyObject_CallFunctionObjArgs(x[0], x[1], x[2], x[3], x[4], x[5], x[6], x[7], x[8], NULL);
}
static PyObject *ways(PyObject *m, PyObject *a) {
    int how; PyObject *f, *x, *k = NULL, *r = NULL, *t;
    if (!PyArg_ParseTuple(a, "iOO|O", &how, &f, &x, &k)) return NULL;
    PyObject *v[2] = {NULL, x};
    switch (how) {
    case 0: return PyObject_CallOneArg(f, x);
    case 1: return PyObject_CallNoArgs(f);
    case 2: return PyObject_Vectorcall(f, v + 1, 1 | PY_VECTORCALL_ARGUMENTS_OFFSET, NULL);
    case 3: t = PyTuple_Pack(1, x); r = PyObject_Call(f, t, k); Py_DECREF(t); return r;
    case 4: t = PyTuple_Pack(1, x); r = PyObject_CallObject(f, t); Py_DECREF(t); return r;
    case 5: return PyObject_CallObject(f, NULL);
    case 6: return PyObject_CallFunction(f, "O", x);
    case 7: return PyObject_CallFunction(f, "(O)", x);
    case 8: return PyObject_CallFunction(f, "Oi", x, 5);
    case 9: return PyObject_CallFunction(f, NULL);
    case 10: return PyObject_CallFunction(f, "");
    case 11: return PyObject_CallFunction(f, "s#", "abc", (Py_ssize_t)2);
    case 12: t = PyTuple_Pack(1, x); r = Py_TYPE(f)->tp_call ? Py_TYPE(f)->tp_call(f, t, k) : NULL; Py_DECREF(t); return r;
    case 13: return PyObject_VectorcallDict(f, v + 1, 1, k);
    case 14: return PyObject_CallFunction(f, "N", PyErr_Format(PyExc_ValueError, "given up"));
    }
    Py_RETURN_NONE;
}
static PyObject *meth(PyObject *m, PyObject *a) {
    int how; PyObject *o, *name, *x = NULL, *r;
    if (!PyArg_ParseTuple(a, "iOU|O", &how, &o, &name, &x)) return NULL;
    const char *n = PyUnicode_AsUTF8(name);
    PyObject *v[3] = {NULL, o, x};
    switch (how) {
    case 0: return PyObject_CallMethod(o, n, NULL);
    case 1: return PyObject_CallMethod(o, n, "O", x);
    case 2: return PyObject_CallMethod(o, n, "(Oi)", x, 3);
    case 3: return PyObject_CallMethodObjArgs(o, name, x, NULL);
    case 4: return PyObject_CallMethodNoArgs(o, name);
    case 5: return PyObject_CallMethodOneArg(o, name, x);
    case 6: return PyObject_VectorcallMethod(name, v + 1, 2 | PY_VECTORCALL_ARGUMENTS_OFFSET, NULL);
    case 7: { PyObject *f = PyObject_GetAttrString(o, n); if (!f) return NULL; r = PyObject_CallFunctionObjArgs(f, x, NULL); Py_DECREF(f); return r; }
    case 8: { PyObject *f = PyObject_GetAttr(o, name); if (!f) return NULL; r = PyObject_CallFunctionObjArgs(f, x, NULL); Py_DECREF(f); return r; }
    }
    Py_RETURN_NONE;
}
static PyObject *attr(PyObject *m, PyObject *a) {
    PyObject *o; const char *n;
    if (!PyArg_ParseTuple(a, "Os", &o, &n)) return NULL;
    return PyObject_GetAttrString(o, n);
}
/* Is there such an attribute? The error goes at once; the counts of the object tell that nothing kept it. */
static PyObject *probe(PyObject *m, PyObject *a) {
    PyObject *o; const char *n; int times, yes = 0;
    if (!PyArg_ParseTuple(a, "Osi", &o, &n, &times)) return NULL;
    Py_ssize_t c = Py_REFCNT(o);
    for (int i = 0; i < times; i++) {
        PyObject *f = PyObject_GetAttrString(o, n);
        if (f) { yes++; Py_DECREF(f); } else { if (!PyErr_ExceptionMatches(PyExc_AttributeError)) return NULL; PyErr_Clear(); }
    }
    return Py_BuildValue("in", yes, Py_REFCNT(o) - c);
}
static PyObject *fetched(PyObject *m, PyObject *a) {
    PyObject *o, *t, *v, *tb; const char *n;
    if (!PyArg_ParseTuple(a, "Os", &o, &n)) return NULL;
    if (PyObject_GetAttrString(o, n)) return NULL;
    PyErr_Fetch(&t, &v, &tb); PyErr_NormalizeException(&t, &v, &tb);
    PyObject *r = Py_BuildValue("NNO", t, v, tb ? tb : Py_None);
    Py_XDECREF(tb);
    return r;
}
/* What the macros say of a function of C. */
static PyObject *inside(PyObject *m, PyObject *a) {
    PyObject *o; const char *n;
    if (!PyArg_ParseTuple(a, "Os", &o, &n)) return NULL;
    PyObject *f = PyObject_GetAttrString(o, n);
    if (!f) return NULL;
    PyObject *r = Py_BuildValue("iiOsi", PyCFunction_Check(f), PyCFunction_CheckExact(f), PyCFunction_GET_SELF(f) == o ? Py_True : Py_False,
        ((PyCFunctionObject *)f)->m_ml->ml_name, PyCFunction_GET_FLAGS(f));
    Py_DECREF(f);
    return r;
}
static PyObject *look(PyObject *m, PyObject *a) {
    PyObject *d, *k;
    if (!PyArg_ParseTuple(a, "OO", &d, &k)) return NULL;
    PyObject *v = PyDict_GetItem(d, k), *w = PyDict_GetItemWithError(d, k);
    if (PyErr_Occurred()) return NULL;
    if (v != w) { PyErr_SetString(PyExc_SystemError, "two answers"); return NULL; }
    return Py_NewRef(v ? v : Py_Ellipsis);
}
/* The adapters of psycopg2: a key made on the spot. */
static PyObject *adapter(PyObject *m, PyObject *a) {
    PyObject *d, *o, *proto;
    if (!PyArg_ParseTuple(a, "OOO", &d, &o, &proto)) return NULL;
    PyObject *k = PyTuple_Pack(2, Py_TYPE(o), proto), *v = PyDict_GetItem(d, k);
    Py_DECREF(k);
    return Py_NewRef(v ? v : Py_Ellipsis);
}
static PyObject *texts(PyObject *m, PyObject *o) {
    PyObject *s = PyObject_Str(o);
    if (!s) return NULL;
    return Py_BuildValue("NNNi", s, PyUnicode_AsUTF8String(s), PyUnicode_AsEncodedString(s, "latin1", "replace"), PyObject_IsTrue(o));
}
static PyObject *decoded(PyObject *m, PyObject *o) {
    char *p; Py_ssize_t n;
    if (PyBytes_AsStringAndSize(o, &p, &n)) return NULL;
    PyObject *l = PyList_New(0), *s;
    const char *encs[] = {"utf-8", "latin-1", "ascii", NULL};
    for (int i = 0; encs[i]; i++) {
        s = PyUnicode_Decode(p, n, encs[i], "replace");
        if (!s) return NULL;
        PyList_Append(l, s); Py_DECREF(s);
    }
    return l;
}
static PyObject *heap(PyObject *m, PyObject *none) { return PyType_FromSpec(&heap_spec); }
static PyObject *counts(PyObject *m, PyObject *none) { PyObject *r = Py_BuildValue("ii", inits, freed); inits = freed = 0; return r; }

/* A thread that Python did not start. */
static void *work(void *f) {
    PyGILState_STATE s = PyGILState_Ensure();
    for (int i = 0; i < 1000; i++) {
        PyObject *n = PyLong_FromLong(i), *b = PyObject_CallFunctionObjArgs((PyObject *)&BoxType, n, NULL), *v = b ? PyObject_CallMethod(b, "get", NULL) : NULL;
        if (v != n) { PyErr_Print(); break; }
        if (PyObject_GetAttrString(b, "nothing")) break;
        PyErr_Clear();
        if (i % 100 == 0) { PyObject *r = PyObject_CallOneArg(f, b); if (!r) PyErr_WriteUnraisable(f); Py_XDECREF(r); }
        Py_DECREF(n); Py_DECREF(b); Py_DECREF(v);
    }
    PyObject *d = PyObject_CallNoArgs((PyObject *)&DeepType);
    if (!d) { PyObject *t, *v, *tb; PyErr_Fetch(&t, &v, &tb); PyObject *r = PyObject_CallOneArg(f, t); Py_XDECREF(r); Py_XDECREF(t); Py_XDECREF(v); Py_XDECREF(tb); }
    PyGILState_Release(s);
    return NULL;
}
static PyObject *apart(PyObject *m, PyObject *f) {
    pthread_t t; pthread_attr_t at; pthread_attr_init(&at); pthread_attr_setstacksize(&at, 64 << 20);
    Py_BEGIN_ALLOW_THREADS
    pthread_create(&t, &at, work, f); pthread_join(t, NULL);
    Py_END_ALLOW_THREADS
    Py_RETURN_NONE;
}

static PyMethodDef funcs[] = {{"objs", objs, METH_VARARGS}, {"ways", ways, METH_VARARGS}, {"meth", meth, METH_VARARGS}, {"attr", attr, METH_VARARGS}, {"probe", probe, METH_VARARGS},
    {"fetched", fetched, METH_VARARGS}, {"inside", inside, METH_VARARGS}, {"look", look, METH_VARARGS}, {"adapter", adapter, METH_VARARGS}, {"texts", texts, METH_O}, {"decoded", decoded, METH_O},
    {"heap", heap, METH_NOARGS}, {"counts", counts, METH_NOARGS}, {"apart", apart, METH_O}, {NULL}};
static struct PyModuleDef def = {PyModuleDef_HEAD_INIT, "direct", NULL, -1, funcs};

PyMODINIT_FUNC PyInit_direct(void) {
    PyTypeObject *types[] = {&BoxType, &DeepType, &CallsType, &BadType, &PlainType, &BareType, &SubListType};
    PyObject *m = PyModule_Create(&def);
    SubListType.tp_base = &PyList_Type;
    heap_slots[2].pfunc = heap_free;
    if (!m) return NULL;
    for (int i = 0; i < 7; i++) if (PyModule_AddType(m, types[i])) return NULL;
    if (PyModule_AddObject(m, "Heap", PyType_FromSpec(&heap_spec))) return NULL;
    return m;
}
