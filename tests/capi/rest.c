/* public functions that few modules call */
#define PY_SSIZE_T_CLEAN
#include <Python.h>
#include <frameobject.h>
#undef PyRun_InteractiveOne
#undef Py_CompileStringFlags
/* behind the macros of these names */
PyObject *Py_CompileStringFlags(const char *, const char *, int, PyCompilerFlags *);
int PyRun_InteractiveOne(FILE *, const char *);

static PyObject *optimize(PyObject *m, PyObject *code) { return PyCode_Optimize(code, NULL, NULL, NULL); }
static PyObject *effect(PyObject *m, PyObject *args) {
  int op, arg, jump = 5;
  if (!PyArg_ParseTuple(args, "ii|i", &op, &arg, &jump)) return NULL;
  return PyLong_FromLong(jump == 5 ? PyCompile_OpcodeStackEffect(op, arg) : PyCompile_OpcodeStackEffectWithJump(op, arg, jump));
}
static PyObject *warn(PyObject *m, PyObject *args) {
  PyObject *cat; const char *msg;
  if (!PyArg_ParseTuple(args, "Os", &cat, &msg)) return NULL;
  if (PyErr_Warn(cat == Py_None ? NULL : cat, msg) < 0) return NULL;
  Py_RETURN_NONE;
}
static PyObject *hash_def(PyObject *m, PyObject *b) {
  PyHash_FuncDef *d = PyHash_GetFuncDef();
  return Py_BuildValue("siin", d->name, d->hash_bits, d->seed_bits, d->hash(PyBytes_AS_STRING(b), PyBytes_GET_SIZE(b)));
}
static PyObject *env(PyObject *m, PyObject *name) { return PyUnicode_FromFormat("%s", Py_GETENV(PyUnicode_AsUTF8(name)) ? Py_GETENV(PyUnicode_AsUTF8(name)) : "(null)"); }
/* the executable of CPython hides this one, which is documented: only a program linked with its static library may call it */
extern int PySignal_SetWakeupFd(int) __attribute__((weak));
static PyObject *wakeup(PyObject *m, PyObject *fd) {
  if (PySignal_SetWakeupFd) return PyLong_FromLong(PySignal_SetWakeupFd(PyLong_AsLong(fd)));
  PyObject *s = PyImport_ImportModule("signal"), *n = PyLong_FromLong(PyLong_AsLong(fd) < 0 ? -1 : PyLong_AsLong(fd)), *r = PyObject_CallMethod(s, "set_wakeup_fd", "N", n);
  Py_DECREF(s);
  return r;
}

/* the lines that Py_UniversalNewlineFgets gives, with a buffer of this size */
static PyObject *fgets_all(PyObject *m, PyObject *args) {
  const char *data; Py_ssize_t len; int n; char buf[64];
  if (!PyArg_ParseTuple(args, "y#i", &data, &len, &n)) return NULL;
  FILE *f = tmpfile(); fwrite(data, 1, len, f); rewind(f);
  PyObject *l = PyList_New(0);
  while (Py_UniversalNewlineFgets(buf, n, f, NULL)) { PyObject *b = PyBytes_FromString(buf); PyList_Append(l, b); Py_DECREF(b); }
  rewind(f);
  if (Py_UniversalNewlineFgets(buf, n, f, l)) PyList_Append(l, Py_None);
  fclose(f);
  return l;
}

static int arenas = 0, given = 0;
static void *my_alloc(void *ctx, size_t n) { given++; return calloc(1, n); }
static void my_free(void *ctx, void *p, size_t n) { free(p); }
static PyObject *arena(PyObject *m, PyObject *unused) {
  PyObjectArenaAllocator old, mine = {&arenas, my_alloc, my_free}, now;
  PyObject_GetArenaAllocator(&old);
  void *p = old.alloc(old.ctx, 1 << 20);
  int ok = p != NULL;
  if (p) { ((char *)p)[(1 << 20) - 1] = 1; old.free(old.ctx, p, 1 << 20); }
  PyObject_SetArenaAllocator(&mine);
  PyObject_GetArenaAllocator(&now);
  ok = ok && now.ctx == &arenas && now.alloc == my_alloc && now.free == my_free;
  PyObject_SetArenaAllocator(&old);
  PyObject_GetArenaAllocator(&now);
  return PyBool_FromLong(ok && now.ctx == old.ctx && now.alloc == old.alloc && now.free == old.free);
}

static PyObject *compile_flags(PyObject *m, PyObject *args) {
  const char *s; int start, flags;
  if (!PyArg_ParseTuple(args, "sii", &s, &start, &flags)) return NULL;
  PyCompilerFlags f = {flags, PY_MINOR_VERSION};
  return Py_CompileStringFlags(s, "<given>", start, &f);
}
static PyObject *one(PyObject *m, PyObject *args) {
  const char *data; Py_ssize_t len; int how, r; PyCompilerFlags f = _PyCompilerFlags_INIT;
  if (!PyArg_ParseTuple(args, "y#i", &data, &len, &how)) return NULL;
  FILE *fp = tmpfile(); fwrite(data, 1, len, fp); rewind(fp);
  PyObject *l = PyList_New(0), *name = PyUnicode_FromString("<file>");
  if (how == 3) { r = PyRun_InteractiveLoopFlags(fp, "<file>", &f); PyList_Append(l, PyLong_FromLong(r)); }
  else for (int i = 0; i < 30; i++) {
    r = how == 0 ? PyRun_InteractiveOne(fp, "<file>") : how == 1 ? PyRun_InteractiveOneFlags(fp, "<file>", &f) : PyRun_InteractiveOneObject(fp, name, &f);
    PyObject *n = PyLong_FromLong(r); PyList_Append(l, n); Py_DECREF(n);
    if (PyErr_Occurred()) { PyList_Append(l, Py_None); PyErr_Clear(); }
    if (r == 11) break;
  }
  fclose(fp); Py_DECREF(name);
  return Py_BuildValue("Ni", l, f.cf_flags);
}

/* slot wrappers */
static PyObject *wrap_plain(PyObject *self, PyObject *args, void *wrapped) { return Py_BuildValue("OOs", self, args, (char *)wrapped); }
static PyObject *wrap_kw(PyObject *self, PyObject *args, void *wrapped, PyObject *kw) { return Py_BuildValue("OOsO", self, args, (char *)wrapped, kw ? kw : Py_None); }
static PyObject *wrap_fail(PyObject *self, PyObject *args, void *wrapped) { PyErr_SetString(PyExc_KeyError, (char *)wrapped); return NULL; }
static struct wrapperbase bases[] = {
  {"plain", 0, NULL, wrap_plain, "plain($self, /, *args)\n--\n\nWhat it is given."},
  {"keywords", 0, NULL, (wrapperfunc)(void (*)(void))wrap_kw, NULL, PyWrapperFlag_KEYWORDS},
  {"fail", 0, NULL, wrap_fail, "No signature."}};
static PyObject *wrapper(PyObject *m, PyObject *args) {
  PyTypeObject *t; int k;
  if (!PyArg_ParseTuple(args, "O!i", &PyType_Type, &t, &k)) return NULL;
  return PyDescr_NewWrapper(t, &bases[k], "wrapped");
}

/* every thread is traced */
static int calls = 0;
static int tracer(PyObject *arg, PyFrameObject *f, int what, PyObject *x) {
  if (what == PyTrace_CALL) {
    PyCodeObject *c = PyFrame_GetCode(f);
    if (PyUnicode_CompareWithASCIIString(c->co_name, "seen") == 0) { calls++; PyList_Append(arg, c->co_name); }
    Py_DECREF(c);
  }
  return 0;
}
static PyObject *all_threads(PyObject *m, PyObject *args) {
  int trace; PyObject *l;
  if (!PyArg_ParseTuple(args, "iO", &trace, &l)) return NULL;
  (trace ? PyEval_SetTraceAllThreads : PyEval_SetProfileAllThreads)(l == Py_None ? NULL : tracer, l == Py_None ? NULL : l);
  Py_RETURN_NONE;
}

static PyMethodDef methods[] = {{"optimize", optimize, METH_O}, {"effect", effect, METH_VARARGS}, {"warn", warn, METH_VARARGS}, {"hash_def", hash_def, METH_O},
  {"env", env, METH_O}, {"wakeup", wakeup, METH_O}, {"fgets_all", fgets_all, METH_VARARGS}, {"arena", arena, METH_NOARGS}, {"compile_flags", compile_flags, METH_VARARGS},
  {"one", one, METH_VARARGS}, {"wrapper", wrapper, METH_VARARGS}, {"all_threads", all_threads, METH_VARARGS}, {NULL}};
static struct PyModuleDef def = {PyModuleDef_HEAD_INIT, "rest", NULL, -1, methods};
PyMODINIT_FUNC PyInit_rest(void) { return PyModule_Create(&def); }
