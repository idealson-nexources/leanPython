// Objects that `malloc` gives, freed by `free`, as cffi makes them: nothing of ours stands before them. A large one begins its pages, so that a read before it ends the process.
#include <Python.h>
#include <stdlib.h>
#include <stddef.h>
typedef struct { PyObject_HEAD PyObject *weak, *held; Py_ssize_t size; char data[1]; } Plain;
static int alive;
static PyTypeObject PlainType;
static void plain_dealloc(Plain *p) { if (p->weak) PyObject_ClearWeakRefs((PyObject *)p); Py_XDECREF(p->held); alive--; Py_TYPE(p)->tp_free(p); }
static PyObject *plain_repr(Plain *p) { return PyUnicode_FromFormat("<plain %zd>", p->size); }
static Py_ssize_t plain_len(Plain *p) { return p->size; }
static PyObject *plain_item(Plain *p, Py_ssize_t i) { if (i >= p->size) { PyErr_SetString(PyExc_IndexError, "end"); return NULL; } return PyLong_FromLong(p->data[i]); }
static PyObject *plain_call(Plain *p, PyObject *a, PyObject *k) { Py_INCREF(p); return (PyObject *)p; }
static PySequenceMethods seq = { .sq_length = (lenfunc)plain_len, .sq_item = (ssizeargfunc)plain_item };
static PyTypeObject PlainType = { PyVarObject_HEAD_INIT(NULL, 0) .tp_name = "plain.Plain", .tp_basicsize = sizeof(Plain), .tp_flags = Py_TPFLAGS_DEFAULT, .tp_dealloc = (destructor)plain_dealloc,
  .tp_repr = (reprfunc)plain_repr, .tp_as_sequence = &seq, .tp_free = free, .tp_weaklistoffset = offsetof(Plain, weak), .tp_call = (ternaryfunc)plain_call };
static PyObject *make(PyObject *m, PyObject *args) {
  Py_ssize_t n; PyObject *held = NULL;
  if (!PyArg_ParseTuple(args, "n|O", &n, &held)) return NULL;
  Plain *p = calloc(1, sizeof(Plain) + n);
  if (!PyObject_Init((PyObject *)p, &PlainType)) return NULL;
  p->size = n; p->held = Py_XNewRef(held); alive++;
  return (PyObject *)p;
}
static PyObject *several(PyObject *m, PyObject *args) {
  PyObject *a = make(m, args); if (!a) return NULL;
  PyObject *b = make(m, args), *l = PyList_New(1), *d = PyDict_New();
  PyList_SET_ITEM(l, 0, make(m, args));
  PyObject *c = make(m, args); PyDict_SetItemString(d, "c", c); Py_DECREF(c);
  return Py_BuildValue("(NNNN)", a, b, l, d);
}
static PyObject *held(PyObject *m, PyObject *o) { return Py_XNewRef(((Plain *)o)->held); }
static PyObject *count(PyObject *m, PyObject *o) { return PyLong_FromLong(alive); }
static PyMethodDef defs[] = { {"make", make, METH_VARARGS}, {"several", several, METH_VARARGS}, {"held", held, METH_O}, {"count", count, METH_NOARGS}, {0} };
static struct PyModuleDef mod = { PyModuleDef_HEAD_INIT, "plain", 0, -1, defs };
PyMODINIT_FUNC PyInit_plain(void) { if (PyType_Ready(&PlainType) < 0) return NULL; return PyModule_Create(&mod); }
