/* The functions of the abstract objects on classes written in Python that redefine the methods of built-in types. */
#include <Python.h>
static PyObject *all(PyObject *m, PyObject *o) {
  PyObject *r = PyList_New(0), *z = PyLong_FromLong(0), *x;
#define A(e) x = e; if (!x) { PyErr_Clear(); x = PyUnicode_FromString("error"); } PyErr_Clear(); PyList_Append(r, x); Py_DECREF(x)
  A(PyLong_FromSsize_t(PyObject_Size(o))); A(PyLong_FromSsize_t(PySequence_Size(o))); A(PyLong_FromSsize_t(PyMapping_Size(o)));
  A(PyObject_GetItem(o, z)); A(PySequence_GetItem(o, 0)); A(PyMapping_GetItemString(o, "a")); A(PyLong_FromLong(PyObject_IsTrue(o)));
  A(PyLong_FromLong(PySequence_Contains(o, z))); A(PyObject_Str(o)); A(PyObject_Repr(o)); A(PyLong_FromSsize_t(PyObject_Hash(o))); A(PyNumber_Add(o, z));
  A(PyNumber_Index(o)); A(PyNumber_Float(o)); A(PyNumber_Long(o)); A(PySequence_Tuple(o)); A(PySequence_List(o)); A(PyObject_RichCompare(o, z, Py_EQ)); A(PyObject_RichCompare(o, z, Py_LT));
  A(PyLong_FromLong(PyLong_AsLong(o))); A(PyFloat_FromDouble(PyFloat_AsDouble(o))); A(PySequence_GetSlice(o, 0, 1)); A(PyLong_FromSsize_t(0)); A(PyObject_Bytes(o)); A(PyNumber_Negative(o)); A(PyNumber_Multiply(o, z)); A(PyObject_Format(o, NULL));
  PyErr_Clear(); Py_DECREF(z); return r; }
/* the functions of one built-in type look at the object itself, never at its class's methods */
static PyObject *direct(PyObject *m, PyObject *o) {
  PyObject *r = PyList_New(0), *z = PyLong_FromLong(0), *x, *k, *v; Py_ssize_t p = 0;
  if (PyDict_Check(o)) {
    A(PyLong_FromSsize_t(PyDict_Size(o))); A(PyLong_FromSsize_t(PyDict_GET_SIZE(o))); A(Py_XNewRef(PyDict_GetItem(o, z))); A(Py_XNewRef(PyDict_GetItemWithError(o, z)));
    A(PyLong_FromLong(PyDict_Contains(o, z))); A(PyLong_FromLong(PyDict_SetItem(o, z, z))); A(PyDict_Keys(o)); A(PyDict_Values(o)); A(PyDict_Items(o));
    A(Py_XNewRef(PyDict_SetDefault(o, z, Py_None))); while (PyDict_Next(o, &p, &k, &v)) { A(Py_NewRef(k)); A(Py_NewRef(v)); }
    A(PyLong_FromLong(PyDict_DelItem(o, z))); PyDict_Clear(o); A(PyLong_FromSsize_t(PyDict_Size(o)));
  } else if (PyList_Check(o)) {
    A(PyLong_FromSsize_t(PyList_Size(o))); A(PyLong_FromSsize_t(PyList_GET_SIZE(o))); A(Py_XNewRef(PyList_GetItem(o, 0))); A(PyList_GetSlice(o, 0, 1)); A(PyList_AsTuple(o));
    A(PyLong_FromLong(PyList_Append(o, z))); A(PyLong_FromLong(PyList_Insert(o, 0, z))); A(PyLong_FromLong(PyList_SetSlice(o, 0, 1, NULL))); A(PyList_AsTuple(o)); A(PyLong_FromLong(PyList_Reverse(o)));
    A(PySequence_Fast(o, "")); A(PyLong_FromLong(PyList_SetItem(o, 0, PyLong_FromLong(9)))); A(PyList_AsTuple(o));
  } else if (PyTuple_Check(o)) { A(PyLong_FromSsize_t(PyTuple_Size(o))); A(Py_XNewRef(PyTuple_GetItem(o, 0))); A(PyTuple_GetSlice(o, 0, 5)); }
  else if (PyUnicode_Check(o)) { A(PyLong_FromSsize_t(PyUnicode_GetLength(o))); A(PyLong_FromLong(PyUnicode_ReadChar(o, 0))); A(PyUnicode_Concat(o, o)); A(PyUnicode_FromObject(o)); A(PyUnicode_AsUTF8String(o)); A(PyUnicode_Substring(o, 0, 1)); }
  else if (PyBytes_Check(o)) { A(PyLong_FromSsize_t(PyBytes_Size(o))); A(PyUnicode_FromString(PyBytes_AsString(o))); A(PyBytes_FromObject(o)); }
  else if (PyLong_Check(o)) { A(PyLong_FromLong(PyLong_AsLong(o))); A(PyFloat_FromDouble(PyLong_AsDouble(o))); A(PyLong_FromVoidPtr(PyLong_AsVoidPtr(o))); }
  else if (PyFloat_Check(o)) { A(PyFloat_FromDouble(PyFloat_AsDouble(o))); A(PyFloat_FromDouble(PyFloat_AS_DOUBLE(o))); }
  else if (PyAnySet_Check(o)) { A(PyLong_FromSsize_t(PySet_Size(o))); A(PyLong_FromLong(PySet_Contains(o, z))); A(PyLong_FromLong(PySet_Add(o, z))); }
  Py_DECREF(z); return r; }
/* a list cut before all its items are there */
static PyObject *cut(PyObject *m, PyObject *a) {
  PyObject *l = PyList_New(5); PyList_SET_ITEM(l, 0, PyLong_FromLong(1)); PyList_SET_ITEM(l, 1, PyUnicode_FromString("b"));
  if (PyList_SetSlice(l, 2, 5, NULL) < 0) return NULL;
  return l; }
static PyMethodDef M[] = {{"all", all, METH_O}, {"direct", direct, METH_O}, {"cut", cut, METH_NOARGS}, {0}};
static struct PyModuleDef D = {PyModuleDef_HEAD_INIT, "override", 0, -1, M};
PyMODINIT_FUNC PyInit_override(void) { return PyModule_Create(&D); }
