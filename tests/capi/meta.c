/* Metaclasses written in C, whose classes hold more than CPython's; exceptions that they leave behind; buffers that C code changes. */
#include <Python.h>
#include <stddef.h>
typedef struct { PyHeapTypeObject base; PyObject *more; } Meta;
static PyObject *meta_new(PyTypeObject *t, PyObject *a, PyObject *k) {
  Meta *c = (Meta *)PyType_Type.tp_new(t, a, k); if (c) c->more = PyList_New(0);
  return (PyObject *)c;
}
static int meta_traverse(Meta *c, visitproc visit, void *arg) { Py_VISIT(c->more); return PyType_Type.tp_traverse((PyObject *)c, visit, arg); }
static int meta_clear(Meta *c) { Py_CLEAR(c->more); return PyType_Type.tp_clear((PyObject *)c); }
static long gone;
static void meta_free(Meta *c) {
  gone++; PyObject_GC_UnTrack(c); Py_CLEAR(c->more); PyObject_GC_Track(c); PyType_Type.tp_dealloc((PyObject *)c);
}
static PyTypeObject MetaType = { PyVarObject_HEAD_INIT(NULL, 0) .tp_name = "meta.Meta", .tp_basicsize = sizeof(Meta), .tp_new = meta_new,
  .tp_doc = "Meta(name, bases, namespace)\n--\n\nIts classes have a list.", .tp_flags = Py_TPFLAGS_DEFAULT | Py_TPFLAGS_TYPE_SUBCLASS | Py_TPFLAGS_BASETYPE | Py_TPFLAGS_HAVE_GC,
  .tp_traverse = (traverseproc)meta_traverse, .tp_clear = (inquiry)meta_clear, .tp_dealloc = (destructor)meta_free };
static PyObject *more(PyObject *m, PyObject *c) { return Py_NewRef(((Meta *)c)->more); }
static PyObject *ended(PyObject *m, PyObject *u) { return PyLong_FromLong(gone); }
/* a number does not hold the object whose address it is */
static PyObject *address(PyObject *m, PyObject *o) { return PyLong_FromVoidPtr(o); }

/* metaclasses that go wrong: an exception before `type_new`, one after it, one that `tp_init` leaves; a call of their own */
static PyObject *before_new(PyTypeObject *t, PyObject *a, PyObject *k) { PyErr_SetString(PyExc_KeyError, "before"); return PyType_Type.tp_new(t, a, k); }
static int left_init(PyObject *o, PyObject *a, PyObject *k) { PyErr_SetString(PyExc_KeyError, "init"); return 0; }
static PyObject *own_call(PyObject *t, PyObject *a, PyObject *k) { return Py_BuildValue("(sOO)", "called", t, a); }
#define KIND(N, ...) static PyTypeObject N = { PyVarObject_HEAD_INIT(NULL, 0) .tp_name = "meta." #N, .tp_flags = Py_TPFLAGS_DEFAULT | Py_TPFLAGS_BASETYPE, __VA_ARGS__ };
KIND(Before, .tp_new = before_new)
KIND(Left, .tp_init = left_init)
KIND(Calls, .tp_call = own_call)

/* `tp_alloc` of a metaclass's classes */
static PyObject *no_alloc(PyTypeObject *t, Py_ssize_t n) { PyErr_Format(PyExc_OverflowError, "no room for %s", t->tp_name); return NULL; }
static PyObject *alloc_fails(PyObject *m, PyObject *c) { ((PyTypeObject *)c)->tp_alloc = no_alloc; Py_RETURN_NONE; }

/* a view whose fields are changed once it is made, as msgspec does; after a call of its method */
static PyObject *part(PyObject *m, PyObject *a) {
  PyObject *o; Py_ssize_t i, n; int cast; if (!PyArg_ParseTuple(a, "Onnp", &o, &i, &n, &cast)) return NULL;
  PyObject *v = PyMemoryView_GetContiguous(o, PyBUF_READ, 'C'); if (!v) return NULL;
  if (cast) { PyObject *w = PyObject_CallMethod(v, "cast", "s", "B"); Py_DECREF(v); if (!(v = w)) return NULL; }
  Py_buffer *b = PyMemoryView_GET_BUFFER(v); b->buf = (char *)b->buf + i; b->len = n; b->shape = &b->len;
  return v;
}
/* the bytes come after the view */
static PyObject *late(PyObject *m, PyObject *a) {
  PyObject *b = PyBytes_FromStringAndSize(NULL, 4), *v = PyMemoryView_FromObject(b);
  memcpy(PyBytes_AS_STRING(b), "late", 4); Py_DECREF(b); return v;
}
/* a bytearray that C code makes shorter by its size alone */
static PyObject *cut(PyObject *m, PyObject *a) {
  PyObject *o; Py_ssize_t n; if (!PyArg_ParseTuple(a, "Yn", &o, &n)) return NULL;
  memset(PyByteArray_AS_STRING(o), 'x', n); PyByteArray_AS_STRING(o)[n] = 0; Py_SET_SIZE(o, n); Py_RETURN_NONE;
}
/* a buffer that is given back by another `Py_buffer`, of which only the object and the place are filled */
static PyObject *kept[8]; static char *place[8]; static Py_ssize_t size[8];
static PyObject *take(PyObject *m, PyObject *a) {
  PyObject *o; int i; Py_buffer b; if (!PyArg_ParseTuple(a, "iO", &i, &o) || PyObject_GetBuffer(o, &b, PyBUF_SIMPLE) < 0) return NULL;
  kept[i] = b.obj; place[i] = b.buf; size[i] = b.len; Py_RETURN_NONE;
}
static PyObject *give(PyObject *m, PyObject *a) {
  int i; if (!PyArg_ParseTuple(a, "i", &i)) return NULL;
  Py_buffer b = {0}; b.obj = kept[i]; b.buf = place[i]; b.len = size[i]; kept[i] = NULL;
  PyObject *r = PyBytes_FromStringAndSize(b.buf, b.len); PyBuffer_Release(&b); return r;
}
static PyMethodDef fs[] = {{"more", more, METH_O}, {"ended", ended, METH_NOARGS}, {"address", address, METH_O}, {"alloc_fails", alloc_fails, METH_O}, 
  {"part", part, METH_VARARGS}, {"late", late, METH_NOARGS}, {"cut", cut, METH_VARARGS}, {"take", take, METH_VARARGS}, {"give", give, METH_VARARGS}, {0}};
static struct PyModuleDef d = {PyModuleDef_HEAD_INIT, "meta", 0, -1, fs};
PyMODINIT_FUNC PyInit_meta(void) {
  PyTypeObject *ts[] = {&MetaType, &Before, &Left, &Calls}; PyObject *m = PyModule_Create(&d);
  for (int i = 0; i < 4; i++) {
    ts[i]->tp_base = &PyType_Type;
    if (PyType_Ready(ts[i]) < 0 || PyModule_AddType(m, ts[i]) < 0) return NULL;
  }
  return m;
}
