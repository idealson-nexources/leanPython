/* PEP 523: a C function evaluates the frames, and has the interpreter do it or not. */
#define Py_BUILD_CORE_MODULE
#include <Python.h>
#include "internal/pycore_frame.h"
static PyObject *log_; static int kind;
static PyInterpreterState *interp(void) { return PyInterpreterState_Get(); }
/* what the block says of the frame: function, position, arguments, namespace, owner, value sent */
static void note(_PyInterpreterFrame *f, int exc) {
  PyObject *code = PyUnstable_InterpreterFrame_GetCode(f), *a = PyList_New(0);
  for (int i = 0; i < f->f_code->co_nlocalsplus; i++) {
    PyObject *v = f->localsplus[i];
    PyList_Append(a, v ? PyCell_Check(v) ? (PyObject *)Py_TYPE(v) : v : Py_Ellipsis); }
  int sent = f->owner == FRAME_OWNED_BY_GENERATOR;
  PyObject *t = Py_BuildValue("(OiiiNiiOO)", ((PyFunctionObject *)f->f_funcobj)->func_name, code == (PyObject *)f->f_code && PyFunction_GetCode(f->f_funcobj) == code,
    PyUnstable_InterpreterFrame_GetLasti(f), PyUnstable_InterpreterFrame_GetLine(f), a, f->f_locals != NULL, exc,
    sent ? _PyFrame_StackPeek(f) : Py_None, PyDict_CheckExact(f->f_globals) && f->f_builtins ? Py_True : Py_False);
  PyList_Append(log_, t); Py_DECREF(t); Py_DECREF(code); }
/* as `_PyFrame_ClearExceptCode` and what follows it */
static void clear(_PyInterpreterFrame *f) {
  for (int i = 0; i < f->stacktop; i++) Py_XDECREF(f->localsplus[i]);
  f->stacktop = 0; Py_XDECREF(f->frame_obj); Py_XDECREF(f->f_locals); Py_DECREF(f->f_funcobj); Py_DECREF(f->f_code); }
static PyObject *eval(PyThreadState *ts, _PyInterpreterFrame *f, int exc) {
  const char *n = PyUnicode_AsUTF8(f->f_code->co_name);
  if (kind == 0) { note(f, exc); return _PyEval_EvalFrameDefault(ts, f, exc); }
  if (n[0] != '_' || n[1] == '_') return _PyEval_EvalFrameDefault(ts, f, exc);
  if (kind == 1) { clear(f); return PyUnicode_FromString("from C"); }
  if (kind == 2) { clear(f); PyErr_SetString(PyExc_KeyError, "from C"); return NULL; }
  if (kind == 3) { Py_XSETREF(f->localsplus[0], PyLong_FromLong(1000)); return _PyEval_EvalFrameDefault(ts, f, exc); }
  if (kind == 4) { PyErr_SetString(PyExc_OSError, "thrown"); return _PyEval_EvalFrameDefault(ts, f, 1); }
  PyObject *r = _PyEval_EvalFrameDefault(ts, f, exc);
  if (kind == 5) return r ? Py_BuildValue("(N)", r) : NULL;
  if (kind == 6 && !r) { PyErr_Clear(); return PyLong_FromLong(-1); }
  return r; }
static PyObject *set(PyObject *m, PyObject *a) {
  PyObject *l; if (!PyArg_ParseTuple(a, "iO", &kind, &l)) return NULL;
  Py_XSETREF(log_, Py_NewRef(l)); _PyInterpreterState_SetEvalFrameFunc(interp(), eval);
  return PyBool_FromLong(_PyInterpreterState_GetEvalFrameFunc(interp()) == eval); }
static PyObject *unset(PyObject *m, PyObject *a) {
  _PyInterpreterState_SetEvalFrameFunc(interp(), _PyEval_EvalFrameDefault);
  return PyBool_FromLong(_PyInterpreterState_GetEvalFrameFunc(interp()) == _PyEval_EvalFrameDefault); }
static PyMethodDef M[] = {{"set", set, METH_VARARGS}, {"unset", unset, METH_NOARGS}, {0}};
static struct PyModuleDef D = {PyModuleDef_HEAD_INIT, "evaluate", 0, -1, M};
PyMODINIT_FUNC PyInit_evaluate(void) { return PyModule_Create(&D); }
