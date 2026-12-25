/* A container made in C whose key is the address of an object: what it held ends once the container was given back.
   What msgspec does with the classes that it reads, reduced by tests/packages. */
#include <Python.h>

enum { ALONE, IN_DICT, FOUND, WALKED, ITSELF, LISTED, DELETED, WITH_LIST };

static PyObject *hold(PyObject *m, PyObject *a) {
  PyObject *o, *e;
  int way;
  if (!PyArg_ParseTuple(a, "Oi", &o, &way)) return NULL;
  if (way == ITSELF) e = Py_NewRef(o);
  else if (way == LISTED) {
    e = PyList_New(1);
    PyList_SET_ITEM(e, 0, Py_NewRef(o));
  } else {
    PyObject *info = way == WITH_LIST ? PyList_New(0) : Py_NewRef(Py_None);
    e = PyTuple_Pack(2, o, info);
    Py_DECREF(info);
  }
  if (way != ALONE) {
    PyObject *d = PyDict_New(), *k = PyLong_FromVoidPtr(o);
    if (PyDict_SetItem(d, k, e) < 0) return NULL;
    if (way == FOUND && PyDict_GetItemWithError(d, k) != e) return NULL;
    if (way == WALKED) {
      Py_ssize_t i = 0;
      PyObject *v;
      while (PyDict_Next(d, &i, NULL, &v)) PyTuple_GET_ITEM(v, 0);
    }
    if (way == DELETED) PyDict_DelItem(d, k);
    Py_DECREF(k);
    Py_DECREF(d);
  }
  Py_DECREF(e);
  Py_RETURN_NONE;
}
static PyMethodDef defs[] = {{"hold", hold, METH_VARARGS}, {0}};
static struct PyModuleDef def = {PyModuleDef_HEAD_INIT, "keyed", 0, -1, defs};
PyMODINIT_FUNC PyInit_keyed(void) { return PyModule_Create(&def); }
