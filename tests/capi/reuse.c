/* What C code does with objects of its own: a tuple filled again when nobody else has it, an instance of a subclass of str
   made field by field, a metaclass that finds the attributes of its classes itself. */
#include <Python.h>
typedef struct { PyObject_HEAD PyObject *pair; long i; } Pairs;
static PyObject *pairs_next(Pairs *s) {
    if (s->i > 5) return NULL;
    PyObject *k = PyUnicode_FromFormat("k%ld", s->i), *v = s->i % 2 ? PyLong_FromLong(1000 + s->i) : Py_BuildValue("[l]", s->i);
    s->i++;
    PyObject *r = s->pair;
    if (Py_REFCNT(r) == 1) {
        PyObject *a = PyTuple_GET_ITEM(r, 0), *b = PyTuple_GET_ITEM(r, 1);
        PyTuple_SET_ITEM(r, 0, k); PyTuple_SET_ITEM(r, 1, v);
        Py_XDECREF(a); Py_XDECREF(b);
        return Py_NewRef(r);
    }
    return Py_BuildValue("(NN)", k, v);
}
static void pairs_dealloc(Pairs *s) { Py_XDECREF(s->pair); PyObject_Free(s); }
/* neither a value nor an exception */
static PyObject *nothing(PyObject *s, void *c) { return NULL; }
static PyGetSetDef pairs_get[] = {{"nothing", nothing}, {NULL}};
static PyTypeObject PairsType = {PyVarObject_HEAD_INIT(NULL, 0) .tp_name = "reuse.Pairs", .tp_basicsize = sizeof(Pairs), .tp_dealloc = (destructor)pairs_dealloc,
    .tp_flags = Py_TPFLAGS_DEFAULT, .tp_iter = PyObject_SelfIter, .tp_iternext = (iternextfunc)pairs_next, .tp_getset = pairs_get};
static PyObject *pairs(PyObject *m, PyObject *a) {
    Pairs *s = PyObject_New(Pairs, &PairsType);
    s->i = 0; s->pair = Py_BuildValue("(OO)", Py_None, Py_None);
    return (PyObject *)s;
}

typedef struct { PyUnicodeObject str; PyObject *more; } Text;
static void text_dealloc(Text *s) { Py_XDECREF(s->more); PyUnicode_Type.tp_dealloc((PyObject *)s); }
static PyTypeObject TextType = {PyVarObject_HEAD_INIT(NULL, 0) .tp_name = "reuse.Text", .tp_basicsize = sizeof(Text), .tp_dealloc = (destructor)text_dealloc,
    .tp_flags = Py_TPFLAGS_DEFAULT | Py_TPFLAGS_UNICODE_SUBCLASS};
/* as `unicode_subtype_new` */
static PyObject *text(PyObject *m, PyObject *u) {
    Text *t = (Text *)TextType.tp_alloc(&TextType, 0);
    PyASCIIObject *a = (PyASCIIObject *)t; PyCompactUnicodeObject *c = (PyCompactUnicodeObject *)t;
    size_t size = PyUnicode_KIND(u) * (PyUnicode_GET_LENGTH(u) + 1);
    void *d = PyObject_Malloc(size); memcpy(d, PyUnicode_DATA(u), size);
    a->length = PyUnicode_GET_LENGTH(u); a->hash = -1;
    a->state.kind = PyUnicode_KIND(u); a->state.ascii = PyUnicode_IS_ASCII(u); a->state.compact = 0;
    ((PyUnicodeObject *)t)->data.any = d;
    if (a->state.ascii) { c->utf8 = d; c->utf8_length = a->length; }
    return (PyObject *)t;
}

/* bytes and texts of its own that C fills again */
static PyObject *own[3];
static PyObject *again(PyObject *m, PyObject *i) {
    long n = PyLong_AsLong(i), k = n % 3;
    if (!own[k]) own[k] = k == 0 ? PyBytes_FromStringAndSize(NULL, 4) : PyUnicode_New(4, k == 1 ? 127 : 0x4000);
    if (Py_REFCNT(own[k]) != 1) return PyErr_Format(PyExc_RuntimeError, "held");
    if (k == 0) memset(PyBytes_AS_STRING(own[k]), 'a' + n / 3, 4);
    else for (int j = 0; j < 4; j++) PyUnicode_WRITE(PyUnicode_KIND(own[k]), PyUnicode_DATA(own[k]), j, (k == 1 ? 'a' : 0x3042) + n / 3);
    return Py_NewRef(own[k]);
}
/* an argument known by the address of its name */
static PyObject *option;
static PyObject *named(PyObject *m, PyObject *const *a, Py_ssize_t n, PyObject *names) {
    if (names) for (Py_ssize_t i = 0; i < PyTuple_GET_SIZE(names); i++) if (PyTuple_GET_ITEM(names, i) == option) return Py_NewRef(a[n + i]);
    return PyErr_Format(PyExc_TypeError, "unexpected keyword argument");
}
/* what the finalizer of a value does, seen just after the release of the value */
static PyObject *slot;
static PyObject *keep(PyObject *m, PyObject *v) { Py_XSETREF(slot, Py_NewRef(v)); Py_RETURN_NONE; }
static PyObject *drop(PyObject *m, PyObject *list) {
    Py_ssize_t before = PyList_GET_SIZE(list);
    PyErr_SetString(PyExc_KeyError, "stays");
    Py_CLEAR(slot);
    int kept = PyErr_ExceptionMatches(PyExc_KeyError);
    PyErr_Clear();
    return Py_BuildValue("nni", before, PyList_GET_SIZE(list), kept);
}
/* what mypyc does: a view of a dict that C makes, and objects without end given back too often */
typedef struct { PyObject_HEAD PyObject *dict; } View;
static PyObject *views(PyObject *m, PyObject *d) {
    PyTypeObject *t[] = {&PyDictKeys_Type, &PyDictValues_Type, &PyDictItems_Type};
    PyObject *r = PyTuple_New(3);
    for (int i = 0; i < 4; i++) {
        View *v = PyObject_GC_New(View, t[i % 3]);
        v->dict = Py_NewRef(d);
        PyObject_GC_Track(v);
        if (i < 3) PyTuple_SET_ITEM(r, i, (PyObject *)v); else Py_DECREF(v);
    }
    return r;
}
static PyObject *lasting(PyObject *m, PyObject *none) {
    PyObject *o[] = {PyTuple_New(0), PyUnicode_FromString(""), PyUnicode_FromString("a"), PyBytes_FromString(""), PyBytes_FromStringAndSize("b", 1), PyUnicode_FromOrdinal(233)};
    int same = o[0] == PyTuple_New(0) && o[1] == PyUnicode_FromStringAndSize("", 0) && o[3] == PyBytes_FromStringAndSize("", 0) && o[4] == PyBytes_FromString("b");
    for (int i = 0; i < 6; i++) if (Py_REFCNT(o[i]) != _Py_IMMORTAL_REFCNT) return PyErr_Format(PyExc_AssertionError, "%d: %zd references to %R", i, Py_REFCNT(o[i]), o[i]);
    for (int i = 0; i < 6; i++) for (int k = 0; k < 5; k++) Py_DECREF(o[i]);
    return Py_BuildValue("(NNNNNN)i", o[0], o[1], o[2], o[3], o[4], o[5], same && o[0] == PyTuple_New(0) && o[2] == PyUnicode_FromString("a"));
}
/* every way to make a text of one character gives the same one; the number of those that do not is printed with a bit for each */
static PyObject *one(PyObject *m, PyObject *ab) {
    PyObject *a = PyUnicode_FromOrdinal('a');
    PyObject *o[] = {PyUnicode_FromString("a"), PyUnicode_FromStringAndSize("abc", 1), PyUnicode_DecodeUTF8("a", 1, NULL), PyUnicode_DecodeASCII("a", 1, NULL),
        PyUnicode_DecodeLatin1("a", 1, NULL), PyUnicode_Decode("a", 1, "utf-8", NULL), PyUnicode_FromKindAndData(1, "a", 1), PyUnicode_FromWideChar(L"a", 1),
        PyUnicode_Substring(ab, 0, 1), PyUnicode_InternFromString("a"), PySequence_GetItem(ab, 0)};
    int bad = 0;
    for (int i = 0; i < 11; i++) if (o[i] != a || Py_REFCNT(o[i]) != _Py_IMMORTAL_REFCNT) bad |= 1 << i;
    return PyLong_FromLong(bad);
}
/* an attribute set on a type that is not ready */
static PyTypeObject EarlyType = {PyVarObject_HEAD_INIT(&PyType_Type, 0) .tp_name = "reuse.Early", .tp_basicsize = sizeof(PyObject), .tp_flags = Py_TPFLAGS_DEFAULT | Py_TPFLAGS_HEAPTYPE};
static PyObject *early(PyObject *m, PyObject *v) {
    PyHeapTypeObject *t = (PyHeapTypeObject *)PyType_GenericAlloc(&PyType_Type, 0);
    memcpy((char *)t + sizeof(PyVarObject), (char *)&EarlyType + sizeof(PyVarObject), sizeof(PyTypeObject) - sizeof(PyVarObject));
    if (PyObject_SetAttrString((PyObject *)t, "early", v) < 0) return NULL;
    t->ht_name = PyUnicode_FromString("Early"); t->ht_qualname = Py_NewRef(t->ht_name);
    if (PyType_Ready(&t->ht_type) < 0) return NULL;
    return (PyObject *)t;
}
static PyObject *digits(PyObject *m, PyObject *a) {
    PyLongObject *r = _PyLong_New(3);
    if (!r) return NULL;
    r->long_value.ob_digit[0] = 1; r->long_value.ob_digit[1] = 0; r->long_value.ob_digit[2] = 5;
    return (PyObject *)r;
}

/* the value that an iterator ends with, as Cython's coroutines read it */
static PyObject *end(PyObject *m, PyObject *it) {
    PyObject *x, *v = NULL;
    while ((x = Py_TYPE(it)->tp_iternext(it))) Py_DECREF(x);
    return _PyGen_FetchStopIterationValue(&v) < 0 ? NULL : v;
}
/* the same, from the block of the exception */
static PyObject *end2(PyObject *m, PyObject *it) {
    PyObject *x, *r;
    while ((x = Py_TYPE(it)->tp_iternext(it))) Py_DECREF(x);
    if (!PyErr_Occurred()) Py_RETURN_NONE;
    x = PyErr_GetRaisedException();
    r = Py_IS_TYPE(x, (PyTypeObject *)PyExc_StopIteration) ? Py_NewRef(((PyStopIterationObject *)x)->value) : Py_NewRef(x);
    Py_DECREF(x); return r;
}
static PyObject *kept_nan;
static PyObject *same(PyObject *m, PyObject *const *a, Py_ssize_t n) {
    Py_XSETREF(kept_nan, Py_NewRef(a[0]));
    return Py_BuildValue("ii", PyObject_RichCompareBool(kept_nan, a[1], Py_EQ), PyObject_RichCompareBool(a[1], kept_nan, Py_NE));
}
/* the frame that runs, known by its address only once it ended: another one, or something else, may stand there next */
static PyObject *frame(PyObject *m, PyObject *hold) {
    PyFrameObject *f = PyEval_GetFrame();
    PyCodeObject *c = PyFrame_GetCode(f);
    PyObject *r = Py_BuildValue("nOiO", (Py_ssize_t)f, c->co_name, PyFrame_GetLineNumber(f), PyObject_IsTrue(hold) ? (PyObject *)f : Py_None);
    Py_DECREF(c); return r;
}
static long asked;
static PyObject *meta_getattro(PyObject *c, PyObject *n) { asked++; return PyType_Type.tp_getattro(c, n); }
static PyTypeObject MetaType = {PyVarObject_HEAD_INIT(NULL, 0) .tp_name = "reuse.Meta", .tp_getattro = meta_getattro,
    .tp_flags = Py_TPFLAGS_DEFAULT | Py_TPFLAGS_BASETYPE};
static PyObject *name(PyObject *m, PyObject *c) { return PyUnicode_FromString(((PyTypeObject *)c)->tp_name); }
static PyMethodDef methods[] = {{"pairs", pairs, METH_NOARGS}, {"text", text, METH_O}, {"name", name, METH_O}, {"again", again, METH_O}, {"early", early, METH_O}, {"views", views, METH_O}, {"lasting", lasting, METH_NOARGS}, {"one", one, METH_O}, {"keep", keep, METH_O}, {"drop", drop, METH_O}, {"named", (PyCFunction)(void *)named, METH_FASTCALL | METH_KEYWORDS}, {"digits", digits, METH_NOARGS}, {"end", end, METH_O}, {"end2", end2, METH_O}, {"same", (PyCFunction)(void *)same, METH_FASTCALL}, {"frame", frame, METH_O}, {NULL}};
static struct PyModuleDef def = {PyModuleDef_HEAD_INIT, "reuse", NULL, -1, methods};
PyMODINIT_FUNC PyInit_reuse(void) {
    option = PyUnicode_InternFromString("option");
    TextType.tp_base = &PyUnicode_Type; MetaType.tp_base = &PyType_Type;
    if (PyType_Ready(&PairsType) < 0 || PyType_Ready(&TextType) < 0 || PyType_Ready(&MetaType) < 0) return NULL;
    PyObject *m = PyModule_Create(&def);
    if (m) PyModule_AddObjectRef(m, "Meta", (PyObject *)&MetaType);
    return m;
}
