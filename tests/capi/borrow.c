// Code that keeps the address of an object without a reference, as long as the object lives: what CPython allows.
#include <Python.h>
#include <structmember.h>

static PyObject *kept[8];
static PyObject *keep(PyObject *m, PyObject *a) {
  int i; PyObject *o;
  if (!PyArg_ParseTuple(a, "iO", &i, &o)) return NULL;
  kept[i] = o;
  Py_RETURN_NONE;
}
static PyObject *same(PyObject *m, PyObject *a) {
  int i; PyObject *o;
  if (!PyArg_ParseTuple(a, "iO", &i, &o)) return NULL;
  return PyBool_FromLong(kept[i] == o);
}
static PyObject *address(PyObject *m, PyObject *o) { return PyLong_FromVoidPtr(o); }

// as the dispatcher of numba: no function of the C API but the one that is called
static PyObject *call(PyObject *m, PyObject *a) {
  PyObject *f = kept[0], *args = PyTuple_GET_SIZE(a) ? a : NULL;
  if (!PyCFunction_Check(f)) return PyErr_Format(PyExc_TypeError, "not a function of C");
  PyCFunction c = PyCFunction_GET_FUNCTION(f);
  if ((PyCFunction_GET_FLAGS(f) & 15) != METH_VARARGS) return PyErr_Format(PyExc_TypeError, "flags %d", PyCFunction_GET_FLAGS(f));
  return c(PyCFunction_GET_SELF(f), args);
}
static PyObject *call_any(PyObject *m, PyObject *a) { return PyObject_Call(kept[0], a, NULL); }

static PyObject *body(PyObject *self, PyObject *a) {
  if (!self) return PyUnicode_FromString("no self");
  return Py_BuildValue("(OO)", self, a ? a : Py_None);
}
static PyMethodDef def = {"made", body, METH_VARARGS, "A function made by C"};
static PyObject *make(PyObject *m, PyObject *a) {
  PyObject *self = NULL, *name = NULL;
  if (!PyArg_ParseTuple(a, "|OO", &self, &name)) return NULL;
  return PyCFunction_NewEx(&def, self, name);
}
static PyObject *method(PyObject *self, PyTypeObject *cls, PyObject *const *a, Py_ssize_t n, PyObject *kw) {
  return Py_BuildValue("(OOn)", self, cls, n);
}
static PyMethodDef mdef = {"with_class", (PyCFunction)(void *)method, METH_METHOD | METH_FASTCALL | METH_KEYWORDS, "With its class"};
static PyObject *make_method(PyObject *m, PyObject *a) {
  PyObject *self, *cls;
  if (!PyArg_ParseTuple(a, "OO", &self, &cls)) return NULL;
  return PyCMethod_New(&mdef, self, NULL, (PyTypeObject *)cls);
}
static PyObject *make_descr(PyObject *m, PyObject *cls) { return PyDescr_NewMethod((PyTypeObject *)cls, &def); }
static PyObject *descr(PyObject *m, PyObject *a) {
  PyMethodDescrObject *d = (PyMethodDescrObject *)kept[1];
  return Py_BuildValue("(OOs)", PyDescr_TYPE(d), PyDescr_NAME(d), d->d_method->ml_name);
}
static int x = 7;
static PyObject *make_capsule(PyObject *m, PyObject *a) { return PyCapsule_New(&x, "borrow.x", NULL); }
static PyObject *capsule(PyObject *m, PyObject *a) {
  int *p = PyCapsule_GetPointer(kept[2], "borrow.x");
  return p ? PyLong_FromLong(*p) : NULL;
}

// what a module has, borrowed for good
static PyObject *from_module(PyObject *m, PyObject *a) {
  const char *mod, *name;
  if (!PyArg_ParseTuple(a, "ss", &mod, &name)) return NULL;
  PyObject *o = PyImport_ImportModule(mod);
  if (!o) return NULL;
  kept[3] = PyDict_GetItemString(PyModule_GetDict(o), name);
  Py_DECREF(o);
  return PyBool_FromLong(kept[3] != NULL);
}
static PyObject *of_module(PyObject *m, PyObject *a) { return Py_NewRef(kept[3]); }
static PyObject *text(PyObject *m, PyObject *a) { return Py_BuildValue("(ns)", PyUnicode_GET_LENGTH(kept[3]), PyUnicode_AsUTF8(kept[3])); }

// a number that is the address of a class
static PyObject *at(PyObject *m, PyObject *a) {
  PyObject *n = PyLong_AsVoidPtr(a);
  return n ? Py_NewRef(n) : NULL;
}
static PyObject *raise_at(PyObject *m, PyObject *a) {
  PyObject *c = PyLong_AsVoidPtr(a);
  if (!PyExceptionClass_Check(c)) return PyErr_Format(PyExc_TypeError, "not an exception");
  PyErr_SetString(c, "raised by its address");
  return NULL;
}
static PyObject *of_c(PyObject *m, PyObject *a) {
  return Py_BuildValue("(NNNNN)", PyLong_FromVoidPtr(PyExc_ValueError), PyLong_FromVoidPtr(&PyLong_Type), PyLong_FromVoidPtr(&PyType_Type),
    PyLong_FromVoidPtr(&PyUnicode_Type), PyLong_FromVoidPtr(PyExc_KeyError));
}

static PyMethodDef defs[] = {
  {"keep", keep, METH_VARARGS}, {"same", same, METH_VARARGS}, {"address", address, METH_O}, {"call", call, METH_VARARGS}, {"call_any", call_any, METH_VARARGS},
  {"make", make, METH_VARARGS}, {"make_method", make_method, METH_VARARGS}, {"make_descr", make_descr, METH_O}, {"descr", descr, METH_NOARGS},
  {"make_capsule", make_capsule, METH_NOARGS}, {"capsule", capsule, METH_NOARGS}, {"from_module", from_module, METH_VARARGS},
  {"of_module", of_module, METH_NOARGS}, {"text", text, METH_NOARGS}, {"at", at, METH_O}, {"raise_at", raise_at, METH_O}, {"of_c", of_c, METH_NOARGS}, {0}};
static struct PyModuleDef mod = {PyModuleDef_HEAD_INIT, "borrow", NULL, -1, defs};
// classes of this metaclass have more fields than those of `type`
static PyObject *room(PyObject *t, PyObject *a) {
  long *n = (long *)((char *)t + PyType_Type.tp_basicsize);
  for (int i = 0; i < 100; i++) if (n[i] != 0 && n[i] != i) return PyErr_Format(PyExc_ValueError, "field %d is %ld", i, n[i]);
  for (int i = 0; i < 100; i++) n[i] = i;
  return PyLong_FromVoidPtr(t);
}
static PyMethodDef wide_defs[] = {{"room", room, METH_NOARGS}, {0}};
static PyType_Slot wide_slots[] = {{Py_tp_methods, wide_defs}, {0}};
static PyType_Spec wide = {"borrow.Wide", 0, 0, Py_TPFLAGS_DEFAULT | Py_TPFLAGS_BASETYPE, wide_slots};
PyMODINIT_FUNC PyInit_borrow(void) {
  PyObject *m = PyModule_Create(&mod);
  wide.basicsize = PyType_Type.tp_basicsize + 100 * sizeof(long);
  if (m && PyModule_AddObject(m, "Wide", PyType_FromSpecWithBases(&wide, (PyObject *)&PyType_Type)) < 0) return NULL;
  return m;
}
