/* What goes wrong in the making of an instance, of an attribute and of a type: the exception comes out, and nothing stays. */
#include <Python.h>
#include <stddef.h>
/* `tp_alloc` that fails: of a type of C, and of classes derived from some that have no `tp_new` of their own */
static PyObject *no_alloc(PyTypeObject *t, Py_ssize_t n) { PyErr_Format(PyExc_OverflowError, "no room for %s", t->tp_name); return NULL; }
static PyTypeObject NoRoom = { PyVarObject_HEAD_INIT(NULL, 0) .tp_name = "faults.NoRoom", .tp_flags = Py_TPFLAGS_DEFAULT | Py_TPFLAGS_BASETYPE,
  .tp_basicsize = sizeof(PyObject), .tp_alloc = no_alloc, .tp_new = PyType_GenericNew };
static PyTypeObject Bare = { PyVarObject_HEAD_INIT(NULL, 0) .tp_name = "faults.Bare", .tp_flags = Py_TPFLAGS_DEFAULT | Py_TPFLAGS_BASETYPE,
  .tp_basicsize = sizeof(PyObject) + 8 };
static PyTypeObject List = { PyVarObject_HEAD_INIT(NULL, 0) .tp_name = "faults.List", .tp_flags = Py_TPFLAGS_DEFAULT | Py_TPFLAGS_BASETYPE };
static PyTypeObject Error = { PyVarObject_HEAD_INIT(NULL, 0) .tp_name = "faults.Error", .tp_flags = Py_TPFLAGS_DEFAULT | Py_TPFLAGS_BASETYPE };
static PyObject *alloc_fails(PyObject *m, PyObject *c) { ((PyTypeObject *)c)->tp_alloc = no_alloc; Py_RETURN_NONE; }

/* the attribute, or that there is none */
static PyObject *quiet(PyObject *m, PyObject *a) {
  PyObject *o, *n, *d = NULL; if (!PyArg_ParseTuple(a, "OO|O", &o, &n, &d)) return NULL;
  PyObject *r = _PyObject_GenericGetAttrWithDict(o, n, d, 1);
  if (r || PyErr_Occurred()) return r;
  return PyUnicode_FromString("not there");
}

/* types that cannot be made: their bases contradict each other, or their dictionary is outside of the instance */
static PyMemberDef outside[] = {{"__dictoffset__", Py_T_PYSSIZET, 4096, Py_READONLY}, {0}};
static PyType_Slot none[] = {{Py_tp_doc, "T()\n--\n\ntext"}, {0}}, out[] = {{Py_tp_members, outside}, {0}};
static PyType_Spec spec0 = {"faults.T", 0, 0, Py_TPFLAGS_DEFAULT, none}, spec1 = {"faults.U", 0, 0, Py_TPFLAGS_DEFAULT, out};
static PyObject *make(PyObject *m, PyObject *a) {
  PyObject *b; int which; if (!PyArg_ParseTuple(a, "iO", &which, &b)) return NULL;
  return PyType_FromModuleAndSpec(m, which ? &spec1 : &spec0, b);
}

static PyMethodDef fs[] = {{"alloc_fails", alloc_fails, METH_O}, {"quiet", quiet, METH_VARARGS}, {"make", make, METH_VARARGS}, {0}};
static struct PyModuleDef d = {PyModuleDef_HEAD_INIT, "faults", 0, -1, fs};
PyMODINIT_FUNC PyInit_faults(void) {
  PyObject *m = PyModule_Create(&d);
  PyTypeObject *ts[] = {&NoRoom, &Bare, &List, &Error}; List.tp_base = &PyList_Type; Error.tp_base = (PyTypeObject *)PyExc_ValueError;
  for (int i = 0; i < 4; i++) if (PyModule_AddType(m, ts[i]) < 0) return NULL;
  return m;
}
