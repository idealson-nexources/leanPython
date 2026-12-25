/* Who has the lock, when C asks for it in all the places where a thread may run: a deallocator, a function that ctypes calls with or without the
   lock, a callback of ctypes, a thread of C, the child of a fork. Between `enter` and `leave` no Python code runs: no other thread may be there. */
#include <Python.h>
#include <pthread.h>
#include <sys/wait.h>
#include <unistd.h>

static volatile int inside, clashes;
static PyObject *call;

static void alone(void) {
  if (__sync_fetch_and_add(&inside, 1)) __sync_fetch_and_add(&clashes, 1);
  for (volatile int i = 0; i < 2000; i++);
  __sync_fetch_and_sub(&inside, 1);
}

/* 100 * had the lock before + 10 * inside + after */
int ask(int calls) {
  int before = PyGILState_Check();
  PyGILState_STATE s = PyGILState_Ensure();
  int in = PyGILState_Check();
  alone();
  for (int i = 0; i < calls; i++) { PyObject *r = PyObject_CallNoArgs(call); if (r) Py_DECREF(r); else PyErr_Print(); }
  alone();
  PyGILState_Release(s);
  return 100 * before + 10 * in + PyGILState_Check();
}
/* the same around a function pointer, which may be one of ctypes */
int through(int (*f)(int), int n) {
  int before = PyGILState_Check(), r = f(n);
  return 100 * before + 10 * (r == n + 1) + PyGILState_Check();
}
/* gives the lock itself, then calls f */
int away(int (*f)(int), int n) {
  PyThreadState *t = PyEval_SaveThread();
  int none = PyGILState_Check(), r = through(f, n);
  PyEval_RestoreThread(t);
  alone();
  return 1000 * none + r;
}

typedef struct { PyObject_HEAD int calls; } Ender;
static void ender_dealloc(Ender *e) {
  PyObject *t, *v, *b; PyErr_Fetch(&t, &v, &b);
  if (ask(e->calls) != 111) clashes += 1000;
  PyErr_Restore(t, v, b);
  Py_TYPE(e)->tp_free(e);
}
static PyTypeObject Ender_Type = { PyVarObject_HEAD_INIT(0, 0) .tp_name = "turn.Ender", .tp_basicsize = sizeof(Ender), .tp_dealloc = (destructor)ender_dealloc,
  .tp_flags = Py_TPFLAGS_DEFAULT };
static PyObject *ender(PyObject *m, PyObject *n) {
  Ender *e = PyObject_New(Ender, &Ender_Type); if (e) e->calls = PyLong_AsLong(n); return (PyObject *)e; }

static PyObject *set_call(PyObject *m, PyObject *f) { Py_INCREF(f); Py_XSETREF(call, f); Py_RETURN_NONE; }
static PyObject *region(PyObject *m, PyObject *no) { alone(); Py_RETURN_NONE; }
static PyObject *clash(PyObject *m, PyObject *no) { return PyLong_FromLong(clashes); }

static void *body(void *n) { long r = 0; for (int i = 0; i < 20; i++) r += ask((int)(long)n) == 10; return (void *)r; }
/* threads that Python does not know; how many calls found the lock as expected */
static PyObject *threads(PyObject *m, PyObject *n) {
  pthread_t t[4]; long all = 0; void *r;
  Py_BEGIN_ALLOW_THREADS
  for (int i = 0; i < 4; i++) pthread_create(&t[i], 0, body, (void *)1L);
  for (int i = 0; i < 4; i++) { pthread_join(t[i], &r); all += (long)r; }
  Py_END_ALLOW_THREADS
  return PyLong_FromLong(all);
}
/* a thread that calls the function at this address twice, while who started it goes on */
static pthread_t last;
static void *twice(void *f) { for (int i = 0; i < 2; i++) ((int (*)(int))f)(1); return 0; }
static PyObject *later(PyObject *m, PyObject *f) { return PyLong_FromLong(pthread_create(&last, 0, twice, PyLong_AsVoidPtr(f))); }
/* once it has ended: how many states of threads there are */
static PyObject *states(PyObject *m, PyObject *no) {
  int n = 0;
  Py_BEGIN_ALLOW_THREADS pthread_join(last, 0); Py_END_ALLOW_THREADS
  for (PyThreadState *t = PyInterpreterState_ThreadHead(PyInterpreterState_Get()); t; t = PyThreadState_Next(t)) n++;
  return PyLong_FromLong(n);
}
/* what C may ask without the lock, in several threads at once, while Python runs */
static volatile int left, asked;
static int answer(void *x) { asked++; return 0; }
static void *bare(void *x) {
  for (int i = 0; i < 2000; i++) {
    PyInterpreterState *in = PyInterpreterState_Main();
    PyMem_RawFree(PyMem_RawRealloc(PyMem_RawMalloc(50), 100));
    if (in != PyInterpreterState_Main() || PyGILState_Check()) __sync_fetch_and_add(&clashes, 1);
    if (i % 20 == 0) {
      PyThreadState *t = PyThreadState_New(in);
      PyEval_RestoreThread(t);
      alone(); PyObject *r = PyObject_CallNoArgs(call); if (r) Py_DECREF(r); else PyErr_Print();
      PyThreadState_Clear(t); PyThreadState_DeleteCurrent();
      while (Py_AddPendingCall(answer, 0) < 0) usleep(100);
    }
  }
  __sync_fetch_and_sub(&left, 1);
  return 0;
}
static PyObject *begin(PyObject *m, PyObject *no) {
  pthread_t t; left = 4; for (int i = 0; i < 4; i++) { pthread_create(&t, 0, bare, 0); pthread_detach(t); } Py_RETURN_NONE; }
/* the calls are made here: CPython, when many come at once, may forget that some wait */
static PyObject *progress(PyObject *m, PyObject *no) { if (Py_MakePendingCalls() < 0) return 0; return Py_BuildValue("ii", left, asked); }
/* a fork made in C, by a thread that has the lock */
static PyObject *child(PyObject *m, PyObject *f) {
  int st = -1;
  PyOS_BeforeFork();
  pid_t p = fork();
  if (p == 0) {
    PyOS_AfterFork_Child();
    int ok = PyGILState_Check() && ask(2) == 111;
    PyObject *r = PyObject_CallNoArgs(f); if (!r) PyErr_Print();
    PyThreadState *t = PyEval_SaveThread(); ok = ok && !PyGILState_Check() && ask(2) == 10; PyEval_RestoreThread(t);
    _exit(ok && r == Py_True ? 0 : 1);
  }
  PyOS_AfterFork_Parent();
  Py_BEGIN_ALLOW_THREADS waitpid(p, &st, 0); Py_END_ALLOW_THREADS
  return PyLong_FromLong(st);
}
/* what a thread of C still has in its keys, once it has used Python for the last time: its end would read there what is given back, and maybe taken by another */
#ifdef __APPLE__
/* 768 keys, which are not checked; mimalloc puts its empty heap back into its own, and that one is part of the program */
#include <dlfcn.h>
static int keys(void) { int n = 0; Dl_info d; for (pthread_key_t k = 0; k < 768; k++) { void *v = pthread_getspecific(k); n += v != 0 && !dladdr(v, &d); } return n; }
#else
static int keys(void) { int n = 0; for (pthread_key_t k = 0; k < 1024; k++) n += pthread_getspecific(k) != 0; return n; }
#endif
static void *once(void *x) { long before = keys(); ask(1); ask(1); return (void *)(keys() - before); }
static PyObject *kept(PyObject *m, PyObject *no) {
  pthread_t t; void *r;
  Py_BEGIN_ALLOW_THREADS pthread_create(&t, 0, once, 0); pthread_join(t, &r); Py_END_ALLOW_THREADS
  return PyLong_FromLong((long)r);
}
static PyMethodDef defs[] = { {"set_call", set_call, METH_O}, {"region", region, METH_NOARGS}, {"clashes", clash, METH_NOARGS}, {"Ender", ender, METH_O},
  {"threads", threads, METH_NOARGS}, {"child", child, METH_O}, {"later", later, METH_O}, {"begin", begin, METH_NOARGS}, {"progress", progress, METH_NOARGS}, {"states", states, METH_NOARGS}, {"kept", kept, METH_NOARGS}, {0} };
static PyModuleDef def = { PyModuleDef_HEAD_INIT, "turn", 0, -1, defs };
PyMODINIT_FUNC PyInit_turn(void) { if (PyType_Ready(&Ender_Type) < 0) return 0; return PyModule_Create(&def); }
