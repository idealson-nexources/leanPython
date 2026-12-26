// Keys that PyDict_Next gave stay good while the dict has them, also when it gets what another dict with equal keys has.
#include <Python.h>
static PyObject *firm(PyObject *m, PyObject *args) {
  PyObject *d, *other, *k, *v, *ks[32]; Py_ssize_t pos = 0, n = 0, same = 0;
  if (!PyArg_ParseTuple(args, "OO", &d, &other)) return NULL;
  while (PyDict_Next(d, &pos, &k, &v)) ks[n++] = k;
  if (PyDict_Update(d, other)) return NULL;
  PyObject *t = PyList_New(0);
  for (Py_ssize_t i = 0; i < n; i++) PyList_Append(t, ks[i]);
  for (pos = 0; PyDict_Next(d, &pos, &k, &v);) for (Py_ssize_t i = 0; i < n; i++) same += ks[i] == k;
  return Py_BuildValue("Nnn", t, n, same);
}
// A key that was put into a dict stays good without a reference of its own.
static PyObject *put(PyObject *m, PyObject *args) {
  PyObject *d; const char *s; int how, r;
  if (!PyArg_ParseTuple(args, "Osi", &d, &s, &how)) return NULL;
  PyObject *k = PyUnicode_FromString(s);
  r = how ? PyDict_SetItem(d, k, Py_None) : PyObject_SetItem(d, k, Py_None);
  Py_DECREF(k);
  if (r) return NULL;
  for (int i = 0; i < 50; i++) Py_DECREF(PyUnicode_FromFormat("other%d", i));
  return PyUnicode_FromFormat("%U %d", k, PyDict_Contains(d, k));
}
static PyMethodDef ms[] = {{"firm", firm, METH_VARARGS}, {"put", put, METH_VARARGS}, {0}};
static struct PyModuleDef md = {PyModuleDef_HEAD_INIT, "firm", 0, -1, ms};
PyMODINIT_FUNC PyInit_firm(void) { return PyModule_Create(&md); }
