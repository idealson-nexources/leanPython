/* `PyFrame_New`, for a function that runs as it was compiled and for one whose bytecode is looked at: the frame then has more slots. */
#include <Python.h>
#include <frameobject.h>
static PyObject *frame(PyObject *m, PyObject *a) {
  PyObject *code, *globals, *locals = NULL;
  if (!PyArg_ParseTuple(a, "O!O!|O", &PyCode_Type, &code, &PyDict_Type, &globals, &locals)) return NULL;
  return (PyObject *)PyFrame_New(PyThreadState_Get(), (PyCodeObject *)code, globals, locals); }
static PyMethodDef defs[] = {{"frame", frame, METH_VARARGS}, {0}};
static PyModuleDef def = {PyModuleDef_HEAD_INIT, "newframe", 0, -1, defs};
PyMODINIT_FUNC PyInit_newframe(void) { return PyModule_Create(&def); }
