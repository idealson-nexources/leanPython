/* Objects of all kinds, each in a cycle, that C sees in several ways and does not keep; and what C does keep. */
#include <Python.h>
#include <frameobject.h>
#ifdef __APPLE__
#include <mach/mach.h>
static Py_ssize_t now(void) { task_vm_info_data_t i; mach_msg_type_number_t n = TASK_VM_INFO_COUNT; return task_info(mach_task_self(), TASK_VM_INFO, (task_info_t)&i, &n) ? 0 : i.phys_footprint; }
#else
#include <unistd.h>
static Py_ssize_t now(void) { long all, r = 0; FILE *f = fopen("/proc/self/statm", "r"); if (f) { if (fscanf(f, "%ld %ld", &all, &r) != 2) r = 0; fclose(f); } return r * sysconf(_SC_PAGESIZE); }
#endif

/* an object with one field, which tells the collector or not */
typedef struct { PyObject_HEAD PyObject *it; } Box;
static int box_traverse(Box *b, visitproc visit, void *arg) { Py_VISIT(b->it); return 0; }
static int box_clear(Box *b) { Py_CLEAR(b->it); return 0; }
static void box_free(Box *b) { if (PyObject_IS_GC((PyObject *)b)) PyObject_GC_UnTrack(b); Py_CLEAR(b->it); Py_TYPE(b)->tp_free(b); }
static PyObject *box_new(PyTypeObject *t, PyObject *a, PyObject *k) {
    PyObject *o; if (!PyArg_ParseTuple(a, "O", &o)) return NULL;
    Box *b = (Box *)t->tp_alloc(t, 0); if (b) b->it = Py_NewRef(o); return (PyObject *)b;
}
static PyObject *box_look(PyObject *b, PyObject *a) { Py_RETURN_NONE; }
static PyMethodDef box_methods[] = {{"look", box_look, METH_NOARGS}, {0}};
static PyTypeObject Open = {PyVarObject_HEAD_INIT(0, 0) .tp_name = "cycle.Open", .tp_basicsize = sizeof(Box), .tp_flags = Py_TPFLAGS_DEFAULT | Py_TPFLAGS_HAVE_GC | Py_TPFLAGS_BASETYPE,
    .tp_new = box_new, .tp_dealloc = (destructor)box_free, .tp_traverse = (traverseproc)box_traverse, .tp_clear = (inquiry)box_clear, .tp_methods = box_methods};
static PyTypeObject Shut = {PyVarObject_HEAD_INIT(0, 0) .tp_name = "cycle.Shut", .tp_basicsize = sizeof(Box), .tp_flags = Py_TPFLAGS_DEFAULT,
    .tp_new = box_new, .tp_dealloc = (destructor)box_free};

/* its functions run when the class that the program made from it is gone; they use the type */
static char ends[1000];
static void last_free(Box *b) {
    PyTypeObject *t = Py_TYPE(b); PyObject_GC_UnTrack(b);
    size_t n = strlen(ends); snprintf(ends + n, sizeof(ends) - n, "%s (%s) %d%d ", t->tp_name, t->tp_base->tp_name, PyObject_TypeCheck((PyObject *)b, t->tp_base), PyObject_IsInstance((PyObject *)b, (PyObject *)t->tp_base));
    Py_CLEAR(b->it); t->tp_free(b);
}
static PyTypeObject Last = {PyVarObject_HEAD_INIT(0, 0) .tp_name = "cycle.Last", .tp_basicsize = sizeof(Box), .tp_flags = Py_TPFLAGS_DEFAULT | Py_TPFLAGS_HAVE_GC | Py_TPFLAGS_BASETYPE,
    .tp_new = box_new, .tp_dealloc = (destructor)last_free, .tp_traverse = (traverseproc)box_traverse};
static PyObject *ended(PyObject *m, PyObject *a) { PyObject *r = PyUnicode_FromString(ends); ends[0] = 0; return r; }
/* the same as a heap type, which has a reference from each object */
static int spec_traverse(Box *b, visitproc visit, void *arg) { Py_VISIT(Py_TYPE(b)); Py_VISIT(b->it); return 0; }
static void spec_free(Box *b) { PyTypeObject *t = Py_TYPE(b); PyObject_GC_UnTrack(b); Py_CLEAR(b->it); t->tp_free(b); Py_DECREF(t); }
static PyType_Slot spec_slots[] = {{Py_tp_new, box_new}, {Py_tp_dealloc, spec_free}, {Py_tp_traverse, spec_traverse}, {Py_tp_clear, box_clear}, {0}};
static PyType_Spec spec = {"cycle.Spec", sizeof(Box), 0, Py_TPFLAGS_DEFAULT | Py_TPFLAGS_HAVE_GC | Py_TPFLAGS_BASETYPE, spec_slots};

/* what is given is looked at in one of these ways, and nothing is kept */
static PyObject *look(PyObject *m, PyObject *o) { Py_RETURN_NONE; }
static PyObject *back(PyObject *m, PyObject *o) { return Py_NewRef(o); }
static PyObject *take(PyObject *m, PyObject *o) { Py_INCREF(o); Py_INCREF(Py_TYPE(o)); Py_DECREF(o); Py_DECREF(Py_TYPE(o)); Py_RETURN_NONE; }
static PyMethodDef mine = {"mine", look, METH_O};
static PyObject *as_self(PyObject *m, PyObject *o) {
    PyObject *f = PyCFunction_New(&mine, o); if (!f) return NULL;
    PyObject *r = PyObject_CallOneArg(f, Py_None); Py_DECREF(f); return r;
}
static PyObject *boxed(PyObject *m, PyObject *o) {
    PyObject *b = PyObject_CallOneArg((PyObject *)&Open, o), *l = PyList_New(1), *t = PyTuple_Pack(1, o), *d = PyDict_New(); if (!b || !l || !t || !d) return NULL;
    PyList_SET_ITEM(l, 0, Py_NewRef(b)); if (PyDict_SetItemString(d, "l", l) || PyDict_SetItemString(d, "t", t)) return NULL;
    Py_DECREF(b); Py_DECREF(l); Py_DECREF(t); return d;
}
/* what it refers to, by functions and macros that lend it */
static PyObject *within(PyObject *m, PyObject *o) {
    Py_ssize_t n = 0, pos = 0; PyObject *k, *v;
    if (PyFunction_Check(o)) {
        n += PyFunction_GetClosure(o) != NULL; n += PyFunction_GET_CODE(o) != NULL; n += PyFunction_GET_GLOBALS(o) != NULL;
        if (PyFunction_GetClosure(o)) for (Py_ssize_t i = 0; i < PyTuple_GET_SIZE(PyFunction_GET_CLOSURE(o)); i++) n += PyCell_GET(PyTuple_GET_ITEM(PyFunction_GET_CLOSURE(o), i)) != NULL;
    } else if (PyList_Check(o)) for (Py_ssize_t i = 0; i < PyList_GET_SIZE(o); i++) n += PyList_GetItem(o, i) == PyList_GET_ITEM(o, i);
    else if (PyDict_Check(o)) while (PyDict_Next(o, &pos, &k, &v)) n += PyDict_GetItem(o, k) == v;
    else if (PyCell_Check(o)) n = PyCell_GET(o) != NULL;
    else if (PyMethod_Check(o)) n = PyMethod_GET_SELF(o) != NULL && PyMethod_GET_FUNCTION(o) != NULL;
    else if (PyType_Check(o)) n = PyTuple_GET_SIZE(((PyTypeObject *)o)->tp_mro) + (_PyType_Lookup((PyTypeObject *)o, PyUnicode_InternFromString("held")) != NULL);
    else if (PyModule_Check(o)) n = PyDict_Size(PyModule_GetDict(o)) > 0;
    else if (PyExceptionInstance_Check(o)) { v = PyException_GetArgs(o); n = PyTuple_GET_SIZE(v); Py_DECREF(v); }
    return PyLong_FromSsize_t(n);
}
static PyObject *attribute(PyObject *m, PyObject *o) {
    PyObject *d = PyObject_Dir(o), *r = PyObject_Repr(o), *t = PyObject_Type(o), *i; PyErr_Clear(); Py_XDECREF(d); Py_XDECREF(r); Py_XDECREF(t);
    PyObject **p = _PyObject_GetDictPtr(o); if (p && *p) { i = PyObject_GetIter(*p); Py_XDECREF(i); }
    Py_RETURN_NONE;
}
/* its type, or itself if it is one: fields, versions, bases */
static PyObject *of_type(PyObject *m, PyObject *o) {
    PyTypeObject *t = PyType_Check(o) ? (PyTypeObject *)o : Py_TYPE(o); int n = 0;
    for (PyTypeObject *b = t; b; b = b->tp_base) n++;
    for (Py_ssize_t i = 0; i < PyTuple_GET_SIZE(t->tp_mro); i++) n += PyType_IsSubtype(t, (PyTypeObject *)PyTuple_GET_ITEM(t->tp_mro, i));
    for (Py_ssize_t i = 0; i < PyTuple_GET_SIZE(t->tp_bases); i++) n += PyType_Check(PyTuple_GET_ITEM(t->tp_bases, i));
    PyUnstable_Type_AssignVersionTag(t); if (t->tp_flags & Py_TPFLAGS_HEAPTYPE) PyType_Modified(t); PyUnstable_Type_AssignVersionTag(t);
    PyObject *l = PyObject_CallMethod((PyObject *)t, "__subclasses__", t == &PyType_Type ? "O" : NULL, t), *q = PyType_GetQualName(t), *f = PyType_FromSpecWithBases(&spec, NULL);
    PyErr_Clear(); Py_XDECREF(l); Py_XDECREF(q); Py_XDECREF(f); return PyLong_FromLong(n);
}
/* the weak reference is made here, with a callback that is the object itself when that can be called */
static PyObject *weakly(PyObject *m, PyObject *o) {
    PyObject *w = PyWeakref_NewRef(o, PyCallable_Check(o) ? o : NULL); if (!w) { PyErr_Clear(); Py_RETURN_NONE; }
    int same = PyWeakref_GET_OBJECT(w) == o; Py_DECREF(w); return PyBool_FromLong(same);
}

/* kept: by a static variable */
static PyObject *held[100]; static int num;
static PyObject *keep(PyObject *m, PyObject *o) { if (num == 100) Py_RETURN_NONE; held[num++] = Py_NewRef(o); return PyLong_FromSize_t((size_t)o); }
static PyObject *kept(PyObject *m, PyObject *i) { long k = PyLong_AsLong(i); return PyLong_FromSize_t((size_t)held[k]); }
static PyObject *again(PyObject *m, PyObject *i) { return Py_NewRef(held[PyLong_AsLong(i)]); }
static PyObject *kept_type(PyObject *m, PyObject *i) { return PyUnicode_FromString(Py_TYPE(held[PyLong_AsLong(i)])->tp_name); }
static PyObject *let_go(PyObject *m, PyObject *a) { while (num > 0) Py_CLEAR(held[--num]); Py_RETURN_NONE; }
/* the argument, and what it lends, are used after a collection that code called from here made */
#define LENT(o) (PyList_Check(o) ? PyList_GET_ITEM(o, 0) : PyFunction_Check(o) ? (PyFunction_GET_CLOSURE(o) ? PyFunction_GET_CLOSURE(o) : PyFunction_GET_KW_DEFAULTS(o)) : PyCell_Check(o) ? PyCell_GET(o) : (PyObject *)Py_TYPE(o))
static PyObject *during(PyObject *m, PyObject *a) {
    PyObject *o, *f; if (!PyArg_ParseTuple(a, "OO", &o, &f)) return NULL;
    PyObject *x = LENT(o);
    PyObject *t = (PyObject *)Py_TYPE(x);
    PyObject *r = PyObject_CallNoArgs(f); if (!r) return NULL; Py_DECREF(r);
    PyObject *y = LENT(o);
    return Py_BuildValue("OOs", x == y ? Py_True : Py_False, t == (PyObject *)Py_TYPE(y) ? Py_True : Py_False, Py_TYPE(y)->tp_name);
}
/* as a number, which may be made an object again while the object lives */
static PyObject *address(PyObject *m, PyObject *o) { PyObject *n = PyLong_FromVoidPtr(o), *r = PyBool_FromLong(PyLong_AsVoidPtr(n) == o); Py_DECREF(n); return r; }
static PyObject *memory(PyObject *m, PyObject *a) { return PyLong_FromSsize_t(now()); }

static PyMethodDef d[] = {{"look", look, METH_O}, {"back", back, METH_O}, {"take", take, METH_O}, {"as_self", as_self, METH_O}, {"boxed", boxed, METH_O}, {"within", within, METH_O},
    {"attribute", attribute, METH_O}, {"weakly", weakly, METH_O}, {"of_type", of_type, METH_O}, {"ended", ended, METH_NOARGS}, {"keep", keep, METH_O}, {"kept", kept, METH_O}, {"again", again, METH_O}, {"kept_type", kept_type, METH_O}, {"let_go", let_go, METH_NOARGS},
    {"during", during, METH_VARARGS}, {"address", address, METH_O}, {"memory", memory, METH_NOARGS}, {0}};
static struct PyModuleDef M = {PyModuleDef_HEAD_INIT, "cycle", 0, -1, d};
PyMODINIT_FUNC PyInit_cycle(void) {
    PyObject *m = PyModule_Create(&M); if (!m || PyType_Ready(&Open) || PyType_Ready(&Shut) || PyType_Ready(&Last)) return NULL;
    PyModule_AddObjectRef(m, "Open", (PyObject *)&Open); PyModule_AddObjectRef(m, "Shut", (PyObject *)&Shut);
    PyModule_AddObjectRef(m, "Last", (PyObject *)&Last); PyModule_AddObject(m, "Spec", PyType_FromSpec(&spec)); return m;
}
