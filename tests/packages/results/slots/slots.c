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
static PyMethodDef fs[] = {{"members", members, METH_O, 0}, {0}};
static struct PyModuleDef d = {PyModuleDef_HEAD_INIT, "slots", 0, -1, fs};
PyMODINIT_FUNC PyInit_slots(void) {
  PyObject *m; MetaType.tp_base = &PyType_Type;
  if (PyType_Ready(&MetaType) < 0 || !(m = PyModule_Create(&d))) return NULL;
  PyModule_AddObjectRef(m, "Meta", (PyObject *)&MetaType); return m;
}
