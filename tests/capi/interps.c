/* Several interpreters: a state for each module, exchanges between two threads' states of one thread, ends in any order. */
#include <Python.h>

typedef struct { PyObject *list, *error; long n; } State;
static PyModuleDef def;
static State *st(PyObject *m) { return PyModule_GetState(m); }

static PyObject *add(PyObject *m, PyObject *x) { State *s = st(m); s->n++; if (PyList_Append(s->list, x) < 0) return NULL; return PyLong_FromLong(s->n); }
static PyObject *items(PyObject *m, PyObject *u) { return Py_NewRef(st(m)->list); }
static PyObject *fail(PyObject *m, PyObject *x) { PyErr_SetObject(st(m)->error, x); return NULL; }
static PyObject *number(PyObject *m, PyObject *u) { return PyLong_FromLongLong(PyInterpreterState_GetID(PyInterpreterState_Get())); }

/* The interpreters made here, by place. */
static PyThreadState *others[8];
static PyObject *start(PyObject *m, PyObject *a)
{
    int i, own = 0; if (!PyArg_ParseTuple(a, "i|i", &i, &own)) return NULL;
    PyThreadState *me = PyThreadState_Get(), *t = NULL;
    PyInterpreterConfig c = {.use_main_obmalloc = 1, .allow_threads = 1, .allow_daemon_threads = 1, .allow_fork = 1, .allow_exec = 1, .gil = PyInterpreterConfig_SHARED_GIL};
    if (own) c = (PyInterpreterConfig){.check_multi_interp_extensions = 1, .allow_threads = 1, .gil = PyInterpreterConfig_OWN_GIL};
    PyStatus s = Py_NewInterpreterFromConfig(&t, &c);
    if (own) PyEval_SaveThread(), PyEval_RestoreThread(me); else PyThreadState_Swap(me);
    if (PyStatus_Exception(s)) { PyErr_SetString(PyExc_RuntimeError, s.err_msg ? s.err_msg : "?"); return NULL; }
    others[i] = t;
    return PyLong_FromLongLong(PyInterpreterState_GetID(PyThreadState_GetInterpreter(t)));
}
/* The same thread goes there, runs the text and comes back. */
static PyObject *run(PyObject *m, PyObject *a)
{
    int i; const char *text; if (!PyArg_ParseTuple(a, "is", &i, &text)) return NULL;
    PyThreadState *me = PyThreadState_Swap(others[i]);
    int r = PyRun_SimpleString(text);
    PyThreadState_Swap(me);
    return PyLong_FromLong(r);
}
/* Many exchanges, with a value built and dropped on each side. */
static PyObject *turns(PyObject *m, PyObject *a)
{
    int i, n; if (!PyArg_ParseTuple(a, "ii", &i, &n)) return NULL;
    PyThreadState *me = PyThreadState_Get(); PyObject *mine = PyList_New(0); long there = 0;
    for (int k = 0; k < n; k++) {
        PyObject *x = PyLong_FromLong(k); PyList_Append(mine, x); Py_DECREF(x);
        PyThreadState_Swap(others[i]);
        PyObject *d = PyDict_New(), *key = PyUnicode_FromFormat("k%d", k), *l = PyList_New(3);
        for (int j = 0; j < 3; j++) PyList_SET_ITEM(l, j, PyLong_FromLong(j + k));
        PyDict_SetItem(d, key, l); there += PyLong_AsLong(PyList_GET_ITEM(PyDict_GetItem(d, key), 2));
        Py_DECREF(l); Py_DECREF(key); Py_DECREF(d);
        PyThreadState_Swap(me);
    }
    return Py_BuildValue("Nl", mine, there);
}
static PyObject *stop(PyObject *m, PyObject *a)
{
    int i = PyLong_AsLong(a);
    PyThreadState *me = PyThreadState_Swap(others[i]); Py_EndInterpreter(others[i]); others[i] = NULL; PyThreadState_Swap(me);
    Py_RETURN_NONE;
}
/* What this interpreter keeps in its dict for C code. */
static PyObject *keep(PyObject *m, PyObject *x)
{
    PyObject *d = PyInterpreterState_GetDict(PyInterpreterState_Get()), *old = Py_XNewRef(PyDict_GetItemString(d, "interps.kept"));
    if (PyDict_SetItemString(d, "interps.kept", x) < 0) return NULL;
    if (!old) Py_RETURN_NONE;
    return old;
}

static int fill(PyObject *m)
{
    State *s = st(m);
    s->list = PyList_New(0); s->error = PyErr_NewException("interps.Error", NULL, NULL); s->n = 0;
    return PyModule_AddObjectRef(m, "Error", s->error);
}
static int visit(PyObject *m, visitproc visit, void *arg) { State *s = st(m); Py_VISIT(s->list); Py_VISIT(s->error); return 0; }
static int clear(PyObject *m) { State *s = st(m); Py_CLEAR(s->list); Py_CLEAR(s->error); return 0; }
static void release(void *m) { clear(m); }
static PyMethodDef defs[] = {{"add", add, METH_O}, {"items", items, METH_NOARGS}, {"fail", fail, METH_O}, {"number", number, METH_NOARGS}, {"start", start, METH_VARARGS},
                             {"run", run, METH_VARARGS}, {"turns", turns, METH_VARARGS}, {"stop", stop, METH_O}, {"keep", keep, METH_O}, {0}};
static PyModuleDef_Slot slots[] = {{Py_mod_exec, fill}, {Py_mod_multiple_interpreters, Py_MOD_MULTIPLE_INTERPRETERS_SUPPORTED}, {0}};
static PyModuleDef def = {PyModuleDef_HEAD_INIT, "interps", 0, sizeof(State), defs, slots, visit, clear, release};
PyMODINIT_FUNC PyInit_interps(void) { return PyModuleDef_Init(&def); }
