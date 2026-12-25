/* What an extension reads after a class: its size and the PyMemberDef of __slots__, which CPython puts at type + basicsize of the metaclass (msgspec's Struct needs them). */
#include <Python.h>
#include <structmember.h>
typedef struct { PyHeapTypeObject base; void *more[4]; } Meta;
static PyTypeObject MetaType = { PyVarObject_HEAD_INIT(NULL, 0) .tp_name = "slots.Meta", .tp_basicsize = sizeof(Meta),
  .tp_flags = Py_TPFLAGS_DEFAULT | Py_TPFLAGS_TYPE_SUBCLASS | Py_TPFLAGS_BASETYPE };
static PyObject *members(PyObject *m, PyObject *t) {
  PyObject *l = PyList_New(0);
  if (!PyType_Check(t)) return PyErr_Format(PyExc_TypeError, "a class");
  PyMemberDef *d = (PyMemberDef *)((char *)t + Py_TYPE(t)->tp_basicsize);
  for (Py_ssize_t i = 0; i < Py_SIZE(t); i++, d++) {
    PyObject *x = Py_BuildValue("(zinz)", d->name, d->type, d->offset, d->name ? "" : "no name");
    PyList_Append(l, x); Py_DECREF(x);
  }
  return Py_BuildValue("nnnnN", Py_SIZE(t), Py_TYPE(t)->tp_basicsize, Py_TYPE(t)->tp_itemsize, ((PyTypeObject *)t)->tp_basicsize, l);
}
/* an object that holds another one, with the collector */
typedef struct { PyObject_HEAD PyObject *x; } Box;
static PyObject *box_new(PyTypeObject *t, PyObject *a, PyObject *k) {
  PyObject *x; if (!PyArg_ParseTuple(a, "O", &x)) return NULL;
  Box *b = (Box *)t->tp_alloc(t, 0); if (b) b->x = Py_NewRef(x);
  return (PyObject *)b;
}
static int box_traverse(Box *b, visitproc visit, void *arg) { Py_VISIT(b->x); return 0; }
static int box_clear(Box *b) { Py_CLEAR(b->x); return 0; }
static void box_free(Box *b) { PyObject_GC_UnTrack(b); Py_CLEAR(b->x); Py_TYPE(b)->tp_free(b); }
static PyTypeObject BoxType = { PyVarObject_HEAD_INIT(NULL, 0) .tp_name = "slots.Box", .tp_basicsize = sizeof(Box), .tp_new = box_new,
  .tp_flags = Py_TPFLAGS_DEFAULT | Py_TPFLAGS_BASETYPE | Py_TPFLAGS_HAVE_GC, .tp_traverse = (traverseproc)box_traverse, .tp_clear = (inquiry)box_clear, .tp_dealloc = (destructor)box_free };
/* the value of a slot at its offset, which C code reads and writes without a descriptor */
static PyObject *at(PyObject *m, PyObject *a) {
  PyObject *o, *v = NULL; Py_ssize_t i; if (!PyArg_ParseTuple(a, "On|O", &o, &i, &v)) return NULL;
  PyMemberDef *d = (PyMemberDef *)((char *)Py_TYPE(o) + Py_TYPE(Py_TYPE(o))->tp_basicsize) + i;
  PyObject **p = (PyObject **)((char *)o + d->offset);
  if (v) Py_XSETREF(*p, Py_NewRef(v));
  return *p ? Py_NewRef(*p) : PyUnicode_FromString("nothing");
}
/* the values of all its slots, read as msgspec does: the dictionary first, then the members of the classes */
static PyObject *all(PyObject *m, PyObject *o) {
  PyObject *l = PyList_New(0), *x = PyObject_GenericGetDict(o, NULL); Py_XDECREF(x); PyErr_Clear();
  for (PyTypeObject *t = Py_TYPE(o); t; t = t->tp_base) if (t->tp_flags & Py_TPFLAGS_HEAPTYPE) {
    PyMemberDef *d = (PyMemberDef *)((char *)t + Py_TYPE(t)->tp_basicsize);
    for (Py_ssize_t i = 0; i < Py_SIZE(t); i++, d++) {
      if (d->offset + 8 > Py_TYPE(o)->tp_basicsize) { PyErr_Format(PyExc_SystemError, "%s stands after the end", d->name); Py_DECREF(l); return NULL; }
      if (d->type == 16) { x = *(PyObject **)((char *)o + d->offset); PyList_Append(l, x ? x : Py_None); }
    }
  }
  return l;
}
static PyMethodDef fs[] = {{"members", members, METH_O, 0}, {"all", all, METH_O, 0}, {"at", at, METH_VARARGS, 0}, {0}};
static struct PyModuleDef d = {PyModuleDef_HEAD_INIT, "slots", 0, -1, fs};
PyMODINIT_FUNC PyInit_slots(void) {
  PyObject *m; MetaType.tp_base = &PyType_Type;
  if (PyType_Ready(&MetaType) < 0 || PyType_Ready(&BoxType) < 0 || !(m = PyModule_Create(&d))) return NULL;
  PyModule_AddObjectRef(m, "Meta", (PyObject *)&MetaType); PyModule_AddObjectRef(m, "Box", (PyObject *)&BoxType); return m;
}
