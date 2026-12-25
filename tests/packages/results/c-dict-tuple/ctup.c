/* What msgspec 0.23.0's TypeBuild does with a class: way 0: a tuple (obj, info), given back; 1: in a dict, given back; 2: also read by PyDict_GetItemWithError; 3: also read by PyDict_Next;
   4: like 1, but the dict holds obj itself; 5: like 1 with a list; 6: like 1, the item deleted before; 7: like 1, with a new object that the collector knows as info (a list) */
#include <Python.h>
static PyObject *go(PyObject *m, PyObject *a) { PyObject *o; int w; if (!PyArg_ParseTuple(a, "Oi", &o, &w)) return 0;
  PyObject *info = w == 7 ? PyList_New(0) : Py_NewRef(Py_None), *e;
  if (w == 4) e = Py_NewRef(o); else if (w == 5) { e = PyList_New(1); PyList_SET_ITEM(e, 0, Py_NewRef(o)); } else e = PyTuple_Pack(2, o, info);
  if (w) { PyObject *d = PyDict_New(), *k = PyLong_FromVoidPtr(o); if (PyDict_SetItem(d, k, e) < 0) return 0; Py_DECREF(e);
    if (w == 2) PyDict_GetItemWithError(d, k); if (w == 3) { Py_ssize_t p = 0; PyObject *v; while (PyDict_Next(d, &p, NULL, &v)) PyTuple_GET_ITEM(v, 0); }
    if (w == 6) PyDict_DelItem(d, k); Py_DECREF(k); Py_DECREF(d); }
  else Py_DECREF(e);
  Py_DECREF(info); Py_RETURN_NONE; }
static PyMethodDef f[] = {{"go", go, METH_VARARGS, 0}, {0}};
static struct PyModuleDef d = {PyModuleDef_HEAD_INIT, "ctup", 0, -1, f};
PyMODINIT_FUNC PyInit_ctup(void) { return PyModule_Create(&d); }
