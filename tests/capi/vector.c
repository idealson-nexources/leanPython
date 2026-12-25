/* PyFunction_SetVectorcall: a C function in the place of the code of a function, which may go on to that code. */
#include <Python.h>
static int depth;
static PyObject *told(PyObject *f, PyObject *const *a, size_t n, PyObject *kw) {
  return Py_BuildValue("(snO)", "C", PyVectorcall_NARGS(n), kw ? kw : Py_None); }
static PyObject *twice(PyObject *f, PyObject *const *a, size_t n, PyObject *kw) {
  depth++;
  PyObject *r = _PyFunction_Vectorcall(f, a, n, kw);
  return r ? Py_BuildValue("(NN)", r, PyLong_FromLong(depth)) : NULL; }
static PyObject *fails(PyObject *f, PyObject *const *a, size_t n, PyObject *kw) { PyErr_SetString(PyExc_KeyError, "from C"); return NULL; }
static PyObject *set(PyObject *m, PyObject *a) {
  PyObject *f; int k; if (!PyArg_ParseTuple(a, "Oi", &f, &k)) return NULL;
  PyFunction_SetVectorcall((PyFunctionObject *)f, k == 0 ? _PyFunction_Vectorcall : k == 1 ? told : k == 2 ? twice : fails);
  if (PyErr_Occurred()) return NULL;
  Py_RETURN_NONE; }
/* an instance of a class made by C counts its class once */
typedef struct { PyObject_HEAD int x; } Obj;
static void obj_free(PyObject *o) { PyTypeObject *t = Py_TYPE(o); t->tp_free(o); Py_DECREF(t); }
static PyType_Slot slots[] = {{Py_tp_dealloc, obj_free}, {0}};
static PyType_Spec spec = {"vector.Obj", sizeof(Obj), 0, Py_TPFLAGS_DEFAULT | Py_TPFLAGS_BASETYPE, slots};
/* instances that the collector does not know are finalized each time that they end */
static PyObject *without_gc(PyObject *m, PyObject *t) {
  PyTypeObject *y = (PyTypeObject *)t;
  y->tp_flags &= ~Py_TPFLAGS_HAVE_GC; y->tp_free = PyObject_Del; y->tp_traverse = NULL; y->tp_clear = NULL; PyType_Modified(y);
  return Py_NewRef(t); }
static PyMethodDef M[] = {{"set", set, METH_VARARGS}, {"without_gc", without_gc, METH_O}, {0}};
static struct PyModuleDef D = {PyModuleDef_HEAD_INIT, "vector", 0, -1, M};
PyMODINIT_FUNC PyInit_vector(void) {
  PyObject *m = PyModule_Create(&D); PyModule_AddObject(m, "Obj", PyType_FromSpec(&spec)); return m; }
