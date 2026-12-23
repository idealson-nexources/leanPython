/* Objects of a C type: the collector, weak references, their own buffer. */
#define PY_SSIZE_T_CLEAN
#include <Python.h>
#include <structmember.h>

/* an object that the collector knows, with weak references and a buffer */
typedef struct { PyObject_HEAD PyObject *link; PyObject *weak; int exports; char data[8]; } Node;
static int alive = 0;
static int node_traverse(Node *n, visitproc visit, void *arg) { Py_VISIT(n->link); return 0; }
static int node_clear(Node *n) { Py_CLEAR(n->link); return 0; }
static void node_dealloc(Node *n) {
    PyObject_GC_UnTrack(n);
    if (n->weak) PyObject_ClearWeakRefs((PyObject *)n);
    node_clear(n); alive--; PyObject_GC_Del(n);
}
static PyObject *node_new(PyTypeObject *t, PyObject *a, PyObject *k) {
    Node *n = PyObject_GC_New(Node, t);
    if (!n) return NULL;
    n->link = NULL; n->weak = NULL; n->exports = 0; memcpy(n->data, "abcdefg", 8); alive++;
    PyObject_GC_Track(n);
    return (PyObject *)n;
}
static int node_getbuffer(Node *n, Py_buffer *v, int flags) {
    if (PyBuffer_FillInfo(v, (PyObject *)n, n->data, 7, 0, flags) < 0) return -1;
    n->exports++; return 0;
}
static void node_release(Node *n, Py_buffer *v) { n->exports--; }
static PyBufferProcs node_buffer = {(getbufferproc)node_getbuffer, (releasebufferproc)node_release};
static PyMemberDef node_members[] = {{"link", T_OBJECT, offsetof(Node, link)}, {"exports", T_INT, offsetof(Node, exports), READONLY}, {NULL}};
static PyTypeObject NodeType = {
    PyVarObject_HEAD_INIT(NULL, 0) .tp_name = "node.Node", .tp_basicsize = sizeof(Node), .tp_flags = Py_TPFLAGS_DEFAULT | Py_TPFLAGS_HAVE_GC,
    .tp_new = node_new, .tp_dealloc = (destructor)node_dealloc, .tp_traverse = (traverseproc)node_traverse, .tp_clear = (inquiry)node_clear,
    .tp_as_buffer = &node_buffer, .tp_members = node_members, .tp_weaklistoffset = offsetof(Node, weak),
};
/* without `tp_clear`: the collector empties what it holds before its release */
static PyTypeObject HeldType = {
    PyVarObject_HEAD_INIT(NULL, 0) .tp_name = "node.Held", .tp_basicsize = sizeof(Node), .tp_flags = Py_TPFLAGS_DEFAULT | Py_TPFLAGS_HAVE_GC,
    .tp_new = node_new, .tp_dealloc = (destructor)node_dealloc, .tp_traverse = (traverseproc)node_traverse,
    .tp_members = node_members, .tp_weaklistoffset = offsetof(Node, weak),
};
/* not to be collected as long as it is busy (greenlet: a stack that waits) */
static int busy = 0;
static int node_is_gc(PyObject *n) { return !busy; }
static PyObject *set_busy(PyObject *m, PyObject *v) { busy = PyObject_IsTrue(v); Py_RETURN_NONE; }
static PyTypeObject BusyType = {
    PyVarObject_HEAD_INIT(NULL, 0) .tp_name = "node.Busy", .tp_basicsize = sizeof(Node), .tp_flags = Py_TPFLAGS_DEFAULT | Py_TPFLAGS_HAVE_GC,
    .tp_new = node_new, .tp_dealloc = (destructor)node_dealloc, .tp_traverse = (traverseproc)node_traverse, .tp_clear = (inquiry)node_clear,
    .tp_members = node_members, .tp_weaklistoffset = offsetof(Node, weak), .tp_is_gc = node_is_gc,
};
/* the list of its weak references is not in the object (multidict) */
static int managed_traverse(PyObject *n, visitproc visit, void *arg) { Py_VISIT(Py_TYPE(n)); return 0; }
static void managed_dealloc(PyObject *n) {
    PyTypeObject *t = Py_TYPE(n);
    PyObject_GC_UnTrack(n); PyObject_ClearWeakRefs(n); alive--; t->tp_free(n); Py_DECREF(t);
}
static PyObject *managed_new(PyTypeObject *t, PyObject *a, PyObject *k) { alive++; return t->tp_alloc(t, 0); }
/* its C code looks for the dictionary in the object (greenlet) */
typedef struct { PyObject_HEAD PyObject *weak; PyObject *dict; } Own;
static PyObject *own_dict(Own *o, void *c) { if (!o->dict) o->dict = PyDict_New(); return Py_XNewRef(o->dict); }
static int own_traverse(Own *o, visitproc visit, void *arg) { Py_VISIT(o->dict); return 0; }
static int own_clear(Own *o) { Py_CLEAR(o->dict); return 0; }
static void own_dealloc(Own *o) {
    PyObject_GC_UnTrack(o);
    if (o->weak) PyObject_ClearWeakRefs((PyObject *)o);
    own_clear(o); Py_TYPE(o)->tp_free(o);
}
static PyGetSetDef own_getset[] = {{"__dict__", (getter)own_dict}, {0}};
static PyTypeObject OwnType = {
    PyVarObject_HEAD_INIT(NULL, 0) .tp_name = "node.Own", .tp_basicsize = sizeof(Own),
    .tp_flags = Py_TPFLAGS_DEFAULT | Py_TPFLAGS_BASETYPE | Py_TPFLAGS_HAVE_GC, .tp_new = PyType_GenericNew, .tp_dealloc = (destructor)own_dealloc,
    .tp_traverse = (traverseproc)own_traverse, .tp_clear = (inquiry)own_clear, .tp_getset = own_getset,
    .tp_dictoffset = offsetof(Own, dict), .tp_weaklistoffset = offsetof(Own, weak),
};
/* a weak reference with a value, made as Cython does (gevent) */
typedef struct { PyWeakReference ref; PyObject *value; } Valued;
static PyTypeObject ValuedType;
static PyObject *valued_new(PyTypeObject *t, PyObject *a, PyObject *k) {
    Valued *v = (Valued *)_PyWeakref_RefType.tp_new(t, a, k);
    if (v) { v->value = Py_NewRef(Py_None); alive++; }
    return (PyObject *)v;
}
static int valued_traverse(Valued *v, visitproc visit, void *arg) { Py_VISIT(v->value); return _PyWeakref_RefType.tp_traverse((PyObject *)v, visit, arg); }
static int valued_clear(Valued *v) { Py_CLEAR(v->value); return _PyWeakref_RefType.tp_clear((PyObject *)v); }
static void valued_dealloc(Valued *v) {
    PyObject_GC_UnTrack(v); Py_CLEAR(v->value); alive--; PyObject_GC_Track(v);
    _PyWeakref_RefType.tp_dealloc((PyObject *)v);
}
static PyMemberDef valued_members[] = {{"value", T_OBJECT, offsetof(Valued, value)}, {0}};
static PyTypeObject ValuedType = {
    PyVarObject_HEAD_INIT(NULL, 0) .tp_name = "node.Valued", .tp_basicsize = sizeof(Valued), .tp_base = NULL,
    .tp_flags = Py_TPFLAGS_DEFAULT | Py_TPFLAGS_BASETYPE | Py_TPFLAGS_HAVE_GC, .tp_new = valued_new, .tp_dealloc = (destructor)valued_dealloc,
    .tp_traverse = (traverseproc)valued_traverse, .tp_clear = (inquiry)valued_clear, .tp_members = valued_members,
};
/* a new one from C, and what it leads to */
static PyObject *valued(PyObject *m, PyObject *const *a, Py_ssize_t n) {
    PyObject *v = PyObject_CallFunctionObjArgs((PyObject *)&ValuedType, a[0], a[1], NULL);
    if (!v) return NULL;
    Py_XSETREF(((Valued *)v)->value, Py_NewRef(a[2]));
    return Py_BuildValue("NiN", v, PyWeakref_CheckRef(v) && !PyWeakref_CheckProxy(v), Py_NewRef(PyWeakref_GetObject(v)));
}
/* are the fields of what `tp_alloc` returns empty? */
static PyObject *empty(PyObject *m, PyObject *ignored) {
    int ok = 1;
    PyTypeObject *types[] = {&NodeType, &BusyType};
    for (int i = 0; i < 2; i++) for (int k = 0; k < 20; k++) {
        PyTypeObject *t = types[i];
        PyObject *o = t->tp_alloc(t, 0);
        for (size_t j = sizeof(PyObject); j < t->tp_basicsize; j++) if (((char *)o)[j]) { ok = 0; ((char *)o)[j] = 0; }
        alive++;
        Py_DECREF(o);
    }
    return PyBool_FromLong(ok);
}
static PyType_Slot managed_slots[] = {{Py_tp_new, managed_new}, {Py_tp_dealloc, managed_dealloc}, {Py_tp_traverse, managed_traverse}, {0, NULL}};
static PyType_Spec managed_spec = {"node.Managed", sizeof(PyObject), 0, Py_TPFLAGS_DEFAULT | Py_TPFLAGS_HAVE_GC | Py_TPFLAGS_MANAGED_WEAKREF, managed_slots};
/* its buffer is refused, but it has operators (numpy's dates) */
static int no_buffer(PyObject *o, Py_buffer *v, int flags) { PyErr_SetString(PyExc_ValueError, "no buffer"); return -1; }
static PyObject *op_mul(PyObject *a, PyObject *b) { return PyUnicode_FromFormat("mul(%s, %s)", Py_TYPE(a)->tp_name, Py_TYPE(b)->tp_name); }
static PyObject *op_add(PyObject *a, PyObject *b) { return PyUnicode_FromFormat("add(%s, %s)", Py_TYPE(a)->tp_name, Py_TYPE(b)->tp_name); }
static PyObject *no_concat(PyObject *a, PyObject *b) { PyErr_SetString(PyExc_TypeError, "no concatenation"); return NULL; }
static PySequenceMethods refuse_sequence = {.sq_concat = no_concat};
static PyObject *nothing(PyObject *s, PyObject *a) { return Py_NewRef(s ? s : Py_None); }
static PyMethodDef nothing_def = {"nothing", nothing, METH_NOARGS};
static PyObject *function(PyObject *m, PyObject *self) { PyObject *n = PyUnicode_FromString("mod"), *f = PyCFunction_NewEx(&nothing_def, self, n); Py_DECREF(n); return f; }
static PyBufferProcs refuse_buffer = {no_buffer, NULL};
static PyNumberMethods refuse_number = {.nb_add = op_add, .nb_multiply = op_mul};
static PyTypeObject RefuseType = {
    PyVarObject_HEAD_INIT(NULL, 0) .tp_name = "node.Refuse", .tp_basicsize = sizeof(PyObject), .tp_flags = Py_TPFLAGS_DEFAULT,
    .tp_new = PyType_GenericNew, .tp_as_buffer = &refuse_buffer, .tp_as_number = &refuse_number, .tp_as_sequence = &refuse_sequence,
};
/* a buffer without dimensions but several bytes (lxml's results), with `internal` never written */
static int flat_buffer(PyObject *o, Py_buffer *v, int flags) {
    v->buf = "0123456789"; v->len = 10; v->itemsize = 1; v->readonly = 1; v->ndim = 0; v->format = NULL;
    v->shape = v->strides = v->suboffsets = NULL; v->obj = Py_NewRef(o); return 0;
}
static PyBufferProcs flat_procs = {flat_buffer, NULL};
static PyTypeObject FlatType = {
    PyVarObject_HEAD_INIT(NULL, 0) .tp_name = "node.Flat", .tp_basicsize = sizeof(PyObject), .tp_flags = Py_TPFLAGS_DEFAULT,
    .tp_new = PyType_GenericNew, .tp_as_buffer = &flat_procs,
};
/* a buffer whose memory held something else */
static PyObject *dirty(PyObject *m, PyObject *o) {
    Py_buffer v; memset(&v, 0x5a, sizeof v);
    if (PyObject_GetBuffer(o, &v, PyBUF_SIMPLE) < 0) return NULL;
    PyObject *r = PyBytes_FromStringAndSize(v.buf, v.len);
    PyBuffer_Release(&v);
    return r;
}
/* what a dict holds keeps its address: the pointer is used without a reference (numpy's loops) */
static PyObject *loops[50];
static PyObject *held; /* the dict, as a ufunc holds its loops */
static PyObject *store(PyObject *m, PyObject *d) {
    Py_XSETREF(held, Py_NewRef(d));
    for (int i = 0; i < 50; i++) {
        PyObject *k = PyLong_FromLong(i); loops[i] = Py_BuildValue("(iN)", i, PyUnicode_FromFormat("loop %d", i));
        int r = PyDict_SetItem(d, k, loops[i]);
        Py_DECREF(k); Py_DECREF(loops[i]);
        if (r < 0) return NULL;
    }
    Py_RETURN_NONE;
}
static PyObject *stored(PyObject *m, PyObject *i) { return Py_NewRef(PyTuple_GET_ITEM(loops[PyLong_AsLong(i)], 1)); }
static PyObject *null_capsule(PyObject *m, PyObject *a) { return PyBool_FromLong(PyCapsule_IsValid(NULL, "x")); }

/* a type with a `tp_vectorcall` of its own, which its subclasses do not have */
static PyObject *fast_new(PyTypeObject *t, PyObject *a, PyObject *k) { puts("tp_new"); fflush(stdout); return t->tp_alloc(t, 0); }
static PyObject *fast_vectorcall(PyObject *t, PyObject *const *a, size_t nf, PyObject *names) {
    printf("tp_vectorcall %zd %zd\n", PyVectorcall_NARGS(nf), names ? PyTuple_GET_SIZE(names) : 0); fflush(stdout);
    if (names) return PyErr_Format(PyExc_TypeError, "%s() takes no keyword arguments", ((PyTypeObject *)t)->tp_name);
    return ((PyTypeObject *)t)->tp_alloc((PyTypeObject *)t, 0);
}
static PyTypeObject FastType = {
    PyVarObject_HEAD_INIT(NULL, 0) .tp_name = "node.Fast", .tp_basicsize = sizeof(PyObject), .tp_flags = Py_TPFLAGS_DEFAULT | Py_TPFLAGS_BASETYPE,
    .tp_new = fast_new, .tp_vectorcall = fast_vectorcall,
};
/* what a finalizer sees: the object ends with its last reference, not later */
static PyObject *consume(PyObject *m, PyObject *a) {
    PyObject *x, *it = PyObject_GetIter(a);
    if (!it) return NULL;
    while ((x = PyIter_Next(it))) {
        PyObject *a = PyObject_GetAttrString(x, "name");
        printf("%s, size %zd", PyUnicode_AsUTF8(a), PyObject_Size(x)); Py_DECREF(a);
        fflush(stdout); Py_DECREF(x); puts(", released"); fflush(stdout);
    }
    Py_DECREF(it);
    if (PyErr_Occurred()) return NULL;
    Py_RETURN_NONE;
}
/* one tuple shown to a function again and again, with another item each time, as the iterators of dicts do; how many references each item gained */
static PyObject *refill(PyObject *m, PyObject *const *a, Py_ssize_t n) {
    PyObject *list = a[1], *t = PyTuple_Pack(1, Py_None), *out = PyList_New(0);
    for (Py_ssize_t i = 0; i < PyList_GET_SIZE(list); i++) {
        PyObject *x = PyList_GET_ITEM(list, i), *old = PyTuple_GET_ITEM(t, 0);
        PyTuple_SET_ITEM(t, 0, Py_NewRef(x)); Py_DECREF(old);
        Py_ssize_t before = Py_REFCNT(x);
        PyObject *r = PyObject_CallOneArg(a[0], t); if (!r) return NULL;
        Py_DECREF(r);
        PyTuple_SET_ITEM(t, 0, Py_NewRef(Py_None)); Py_DECREF(x);
        r = PyObject_CallOneArg(a[0], t); Py_XDECREF(r);
        r = PyLong_FromSsize_t(Py_REFCNT(x) - before); PyList_Append(out, r); Py_DECREF(r);
    }
    Py_DECREF(t);
    return out;
}
static PyObject *walk(PyObject *m, PyObject *a) {
    PyObject *x, *it = PyObject_GetIter(a);
    Py_ssize_t n = 0;
    if (!it) return NULL;
    while ((x = PyIter_Next(it))) { n += PyTuple_GET_SIZE(x); Py_DECREF(x); }
    Py_DECREF(it);
    return PyErr_Occurred() ? NULL : PyLong_FromSsize_t(n);
}
static PyObject *count(PyObject *m, PyObject *a) { return PyLong_FromLong(alive); }

static PyMethodDef methods[] = {{"count", count, METH_NOARGS}, {"function", function, METH_O}, {"dirty", dirty, METH_O}, {"store", store, METH_O}, {"stored", stored, METH_O},
    {"null_capsule", null_capsule, METH_NOARGS}, {"set_busy", set_busy, METH_O}, {"empty", empty, METH_NOARGS}, {"valued", (PyCFunction)(void *)valued, METH_FASTCALL}, {"consume", consume, METH_O}, {"walk", walk, METH_O}, {"refill", (PyCFunction)(void *)refill, METH_FASTCALL}, {NULL}};
static struct PyModuleDef def = {PyModuleDef_HEAD_INIT, "node", NULL, -1, methods};
PyMODINIT_FUNC PyInit_node(void) {
    if (PyType_Ready(&NodeType) < 0 || PyType_Ready(&HeldType) < 0 || PyType_Ready(&RefuseType) < 0 || PyType_Ready(&FlatType) < 0 || PyType_Ready(&BusyType) < 0 || PyType_Ready(&OwnType) < 0 || PyType_Ready(&FastType) < 0 || (ValuedType.tp_base = &_PyWeakref_RefType, PyType_Ready(&ValuedType) < 0)) return NULL;
    PyObject *m = PyModule_Create(&def);
    if (m) PyModule_AddObjectRef(m, "Node", (PyObject *)&NodeType);
    if (m) PyModule_AddObjectRef(m, "Held", (PyObject *)&HeldType);
    if (m) PyModule_AddObjectRef(m, "Refuse", (PyObject *)&RefuseType);
    if (m) PyModule_AddObjectRef(m, "Flat", (PyObject *)&FlatType);
    if (m) PyModule_AddObjectRef(m, "Busy", (PyObject *)&BusyType);
    if (m) PyModule_AddObjectRef(m, "Own", (PyObject *)&OwnType);
    if (m) PyModule_AddObjectRef(m, "Fast", (PyObject *)&FastType);
    if (m) PyModule_AddObjectRef(m, "Valued", (PyObject *)&ValuedType);
    if (m) PyModule_AddObject(m, "Managed", PyType_FromSpec(&managed_spec));
    return m;
}
