/* Exceptions that hold, one way or another, the container that has them, which C has seen: what it took from there is borrowed, which the container keeps. */
#include <Python.h>
#define SEE(x) do { PyObject *x_ = (x); if (x_) n += (Py_TYPE(x_) != NULL); else PyErr_Clear(); } while (0)
static Py_ssize_t see(PyObject *o) {
    Py_ssize_t n = 0, pos = 0; PyObject *k, *v; if (!o) return 0;
    if (PyDict_Check(o)) while (PyDict_Next(o, &pos, &k, &v)) n += PyDict_GetItem(o, k) == v;
    else if (PyList_Check(o)) for (; n < PyList_GET_SIZE(o) && PyList_GET_ITEM(o, n); n++);
    else if (PyTuple_Check(o)) for (; n < PyTuple_GET_SIZE(o) && PyTuple_GET_ITEM(o, n); n++);
    else if (PyCell_Check(o)) SEE(PyCell_GET(o));
    else if (PyAnySet_Check(o)) { Py_hash_t h; while (_PySet_NextEntry(o, &pos, &k, &h)) SEE(k); }
    else if (PyFunction_Check(o)) { SEE(PyFunction_GetDefaults(o)); SEE(PyFunction_GetClosure(o)); SEE(PyFunction_GetGlobals(o)); SEE(PyFunction_GetCode(o)); }
    else if (PyModule_Check(o)) { SEE(PyModule_GetDict(o)); n += see(PyModule_GetDict(o)); }
    else if (PyExceptionInstance_Check(o)) {
        PyBaseExceptionObject *e = (PyBaseExceptionObject *)o; PyObject *x;
        SEE(e->args); n += see(e->args);
        if ((x = PyException_GetCause(o))) { SEE(x); Py_DECREF(x); }
        if ((x = PyException_GetContext(o))) { SEE(x); Py_DECREF(x); }
        if ((x = PyException_GetTraceback(o))) { SEE(x); Py_DECREF(x); }
    }
    if (Py_TYPE(o)->tp_flags & Py_TPFLAGS_HEAPTYPE) { PyObject *d = PyObject_GenericGetDict(o, NULL); n += see(d); Py_XDECREF(d); PyErr_Clear(); }
    return n;
}
/* the objects in the container are looked at too */
static PyObject *lend(PyObject *m, PyObject *o) {
    see(o);
    if (PyList_Check(o)) for (Py_ssize_t i = 0; i < PyList_GET_SIZE(o); i++) see(PyList_GET_ITEM(o, i));
    if (PyDict_Check(o)) { Py_ssize_t pos = 0; PyObject *k, *v; while (PyDict_Next(o, &pos, &k, &v)) see(v); }
    Py_RETURN_NONE;
}
/* An object that has no tp_clear: when it goes, it looks at what it holds, which the collector may have cleared already, and changes it. */
typedef struct { PyObject_HEAD PyObject *it; int says; } Late;
static int freed, bad;
static char text[4000];
#define SAY(...) do { size_t n_ = strlen(text); snprintf(text + n_, sizeof text - n_, __VA_ARGS__); } while (0)
static void say(PyObject *o, int deep) {
    if (!o) { SAY("-"); return; }
    SAY("%s", Py_TYPE(o)->tp_name);
    if (deep > 2) return;
    if (PyDict_Check(o)) SAY("(%zd %zd %s)", PyDict_Size(o), PyDict_GET_SIZE(o), PyDict_GetItemString(o, "a") ? "a" : "-");
    else if (PyList_Check(o)) SAY("(%zd %zd)", PyList_Size(o), PyList_GET_SIZE(o));
    else if (PyByteArray_Check(o)) SAY("(%zd)", PyByteArray_Size(o));
    else if (PyMemoryView_Check(o)) { PyObject *x = PyObject_GetAttrString(o, "nbytes"); say(x, 3); Py_XDECREF(x); }
    else if (PySet_Check(o)) SAY("(%zd)", PySet_Size(o));
    else if (PyTuple_Check(o)) { SAY("("); for (Py_ssize_t i = 0; i < PyTuple_GET_SIZE(o); i++) { say(PyTuple_GET_ITEM(o, i), deep + 1); SAY(","); } SAY(")"); }
    else if (PyCell_Check(o)) { PyObject *x = PyCell_Get(o); SAY("("); say(x, deep + 1); SAY(")"); Py_XDECREF(x); }
    else if (PyFunction_Check(o)) { SAY("("); say(PyFunction_GetDefaults(o), 3); say(PyFunction_GetKwDefaults(o), 3); say(PyFunction_GetClosure(o), 3); say(PyFunction_GetAnnotations(o), 3); say(PyFunction_GetCode(o), 3); SAY(")"); }
    else if (PyModule_Check(o)) { PyObject *d = PyModule_GetDict(o); SAY("(%zd)", d ? PyDict_Size(d) : 0); }
    else if (PyGen_Check(o)) { PyObject *r = NULL; int k = PyIter_Send(o, Py_None, &r); SAY("(%d)", k); Py_XDECREF(r); }
    else if (PyIter_Check(o)) { PyObject *r = PyIter_Next(o); SAY("("); say(r, deep + 1); SAY(")"); Py_XDECREF(r); }
    else for (const char *const *n = (const char *const[]){"a", "x", "__name__", 0}; *n; n++) {
        PyObject *x = PyObject_GetAttrString(o, *n); SAY(" .%s=", *n); if (!x) PyErr_Clear();
        if (x && PyUnicode_Check(x)) SAY("%s", PyUnicode_AsUTF8(x)); else say(x, 3); Py_XDECREF(x);
    }
    if (PyErr_Occurred()) { SAY("!%s", ((PyTypeObject *)PyErr_Occurred())->tp_name); PyErr_Clear(); }
}
static void change(PyObject *o) {
    if (PyDict_Check(o)) bad += PyDict_Size(o) < 0 || PyDict_SetItemString(o, "late", Py_None) || PyDict_DelItemString(o, "late");
    else if (PyList_Check(o)) bad += PyList_Size(o) < 0 || PyList_Append(o, Py_None) || PyList_SetSlice(o, PyList_Size(o) - 1, PyList_Size(o), NULL);
    else if (PySet_Check(o)) bad += PySet_Size(o) < 0 || PySet_Add(o, Py_None) || PySet_Discard(o, Py_None) != 1;
    else if (PyCell_Check(o)) bad += PyCell_Set(o, Py_None);
    else if (PyModule_Check(o)) bad += PyModule_GetDict(o) && PyModule_AddObjectRef(o, "late", Py_None);
    else if (!PyTuple_Check(o) && !PyFunction_Check(o) && !PyContext_CheckExact(o)) { if (PyObject_SetAttrString(o, "late", Py_None)) { PyErr_Clear(); } }
    if (PyErr_Occurred()) PyErr_WriteUnraisable(NULL);
}
static int late_traverse(Late *b, visitproc visit, void *arg) { Py_VISIT(b->it); return 0; }
static void late_free(Late *b) {
    PyObject *o = b->it; PyObject_GC_UnTrack(b); freed++;
    if (o) { if (b->says) { SAY("["); say(o, 0); SAY("]"); } else see(o); change(o); }
    Py_CLEAR(b->it); Py_TYPE(b)->tp_free(b);
}
static PyObject *late_new(PyTypeObject *t, PyObject *a, PyObject *k) {
    PyObject *o; int says = 0; if (!PyArg_ParseTuple(a, "O|i", &o, &says)) return NULL;
    Late *b = (Late *)t->tp_alloc(t, 0); if (b) { b->it = Py_NewRef(o); b->says = says; } return (PyObject *)b;
}
static PyTypeObject LateT = {PyVarObject_HEAD_INIT(0, 0) .tp_name = "raised.Late", .tp_basicsize = sizeof(Late), .tp_flags = Py_TPFLAGS_DEFAULT | Py_TPFLAGS_HAVE_GC,
    .tp_new = late_new, .tp_dealloc = (destructor)late_free, .tp_traverse = (traverseproc)late_traverse};
/* a list and a dict of C that look at themselves when they go */
static void list_free(PyObject *o) { freed++; Py_SET_REFCNT(o, 1); SAY("["); say(o, 0); SAY("]"); change(o); Py_SET_REFCNT(o, 0); PyList_Type.tp_dealloc(o); }
static void dict_free(PyObject *o) { freed++; Py_SET_REFCNT(o, 1); SAY("["); say(o, 0); SAY("]"); change(o); Py_SET_REFCNT(o, 0); PyDict_Type.tp_dealloc(o); }
static PyTypeObject ListT = {PyVarObject_HEAD_INIT(0, 0) .tp_name = "raised.List", .tp_basicsize = sizeof(PyListObject), .tp_flags = Py_TPFLAGS_DEFAULT | Py_TPFLAGS_HAVE_GC, .tp_dealloc = list_free};
static PyTypeObject DictT = {PyVarObject_HEAD_INIT(0, 0) .tp_name = "raised.Dict", .tp_basicsize = sizeof(PyDictObject), .tp_flags = Py_TPFLAGS_DEFAULT | Py_TPFLAGS_HAVE_GC, .tp_dealloc = dict_free};
static PyObject *said(PyObject *m, PyObject *a) { PyObject *r = PyUnicode_FromString(text); text[0] = 0; return r; }
static PyObject *numbers(PyObject *m, PyObject *a) { PyObject *r = Py_BuildValue("ii", freed, bad); freed = bad = 0; return r; }
static PyMethodDef d[] = {{"lend", lend, METH_O}, {"numbers", numbers, METH_NOARGS}, {"said", said, METH_NOARGS}, {0}};
static struct PyModuleDef M = {PyModuleDef_HEAD_INIT, "raised", 0, -1, d};
PyMODINIT_FUNC PyInit_raised(void) { 
    ListT.tp_base = &PyList_Type; ListT.tp_traverse = PyList_Type.tp_traverse; ListT.tp_clear = PyList_Type.tp_clear;
    DictT.tp_base = &PyDict_Type; DictT.tp_traverse = PyDict_Type.tp_traverse; DictT.tp_clear = PyDict_Type.tp_clear;
    PyObject *m = PyModule_Create(&M); if (!m || PyType_Ready(&LateT) || PyType_Ready(&ListT) || PyType_Ready(&DictT)) return NULL;
    PyModule_AddObjectRef(m, "Late", (PyObject *)&LateT); PyModule_AddObjectRef(m, "List", (PyObject *)&ListT); PyModule_AddObjectRef(m, "Dict", (PyObject *)&DictT); return m;
 }
