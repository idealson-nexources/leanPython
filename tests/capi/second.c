/* Errors, imports, a module made in several steps, with a state. */
#define PY_SSIZE_T_CLEAN
#include <Python.h>
#include <marshal.h>
#include <errno.h>
typedef struct { PyObject *Error; PyObject *Doc; int count; } state;

static PyObject *errno_(PyObject *m, PyObject *a) {
    int n; PyObject *f = NULL, *g = NULL;
    if (!PyArg_ParseTuple(a, "i|OO", &n, &f, &g)) return NULL;
    errno = n;
    return g ? PyErr_SetFromErrnoWithFilenameObjects(PyExc_OSError, f, g) : f ? PyErr_SetFromErrnoWithFilenameObject(PyExc_OSError, f) : PyErr_SetFromErrno(PyExc_OSError);
}
static PyObject *own(PyObject *m, PyObject *a) {
    state *s = PyModule_GetState(m);
    s->count++;
    return PyErr_Format(s->Error, "call %d", s->count);
}
static PyObject *noimport(PyObject *m, PyObject *a) {
    return PyErr_SetImportError(Py_BuildValue("s", "message"), Py_BuildValue("s", "name"), Py_BuildValue("s", "path"));
}
static PyObject *warn(PyObject *m, PyObject *a) {
    int level;
    if (!PyArg_ParseTuple(a, "i", &level)) return NULL;
    if (PyErr_WarnEx(PyExc_DeprecationWarning, "old", level) < 0) return NULL;
    if (PyErr_WarnFormat(PyExc_UserWarning, level, "%s %d", "new", level) < 0) return NULL;
    if (PyErr_WarnExplicit(NULL, "explicit", "file.c", 7, "mod", NULL) < 0) return NULL;
    if (PyErr_WarnExplicitFormat(PyExc_FutureWarning, "file.c", 8, "mod", NULL, "%s", "formatted") < 0) return NULL;
    Py_RETURN_NONE;
}
static PyObject *handled(PyObject *m, PyObject *a) {
    PyObject *t, *v, *tb;
    PyErr_GetExcInfo(&t, &v, &tb);
    PyObject *r = Py_BuildValue("(OOi)", t ? t : Py_None, v ? v : Py_None, tb != NULL);
    Py_XDECREF(t); Py_XDECREF(v); Py_XDECREF(tb);
    return r;
}
static PyObject *with_handled(PyObject *m, PyObject *a) {
    /* as an `except` clause of Cython does */
    PyObject *e, *f, *mod;
    if (!PyArg_ParseTuple(a, "OOO", &e, &mod, &f)) return NULL;
    PyObject *old = PyErr_GetHandledException();
    PyErr_SetHandledException(e);
    PyObject *d = PyModule_GetDict(mod);
    PyObject *r = PyImport_ImportModule("second_helper");
    PyErr_SetHandledException(old);
    Py_XDECREF(old);
    return d ? r : NULL;
}
static PyObject *fetch(PyObject *m, PyObject *a) {
    PyObject *t, *v, *tb;
    PyErr_SetString(PyExc_KeyError, "k");
    int is = PyErr_ExceptionMatches(PyExc_LookupError), isnt = PyErr_ExceptionMatches(PyExc_OSError);
    PyErr_Fetch(&t, &v, &tb);
    PyErr_NormalizeException(&t, &v, &tb);
    PyObject *r = Py_BuildValue("iiiOO", is, isnt, PyErr_Occurred() == NULL, t, v);
    PyErr_Restore(t, v, tb);
    PyObject *e = PyErr_GetRaisedException();
    PyException_SetCause(e, Py_BuildValue("O", PyTuple_GET_ITEM(r, 4)));
    PyErr_SetString(PyExc_ValueError, "outer");
    PyObject *o = PyErr_GetRaisedException();
    PyException_SetContext(o, e);
    PyObject *c = PyException_GetContext(o), *n = PyException_GetCause(o);
    PyObject *q = Py_BuildValue("NONO", r, o, c, n ? n : Py_None);
    Py_DECREF(o);
    return q;
}
static PyObject *unraisable(PyObject *m, PyObject *o) {
    PyErr_SetString(PyExc_ValueError, "lost"); PyErr_WriteUnraisable(o); Py_RETURN_NONE;
}
static PyObject *print(PyObject *m, PyObject *o) { PyErr_SetString(PyExc_ValueError, "printed"); PyErr_Print(); Py_RETURN_NONE; }
static PyObject *imports(PyObject *m, PyObject *o) {
    PyObject *math = PyImport_ImportModule("os.path"), *b = PyImport_AddModule("second_made"), *g = PyImport_GetModule(Py_BuildValue("s", "nothing.here"));
    PyObject *j = PyImport_ImportModuleLevel("json.decoder", NULL, NULL, Py_BuildValue("[s]", "JSONDecoder"), 0);
    if (!math || !b || !j) return NULL;
    return Py_BuildValue("NOiNl", math, b, g == NULL, j, PyImport_GetMagicNumber());
}
static PyObject *missing(PyObject *m, PyObject *o) { return PyImport_ImportModule("nothing.here"); }
static PyObject *run(PyObject *m, PyObject *a) {
    const char *n; PyObject *c;
    if (!PyArg_ParseTuple(a, "sO", &n, &c)) return NULL;
    return PyImport_ExecCodeModule(n, c);
}
static PyObject *marshal(PyObject *m, PyObject *o) {
    PyObject *b = PyMarshal_WriteObjectToString(o, 4);
    if (!b) return NULL;
    return PyMarshal_ReadObjectFromString(PyBytes_AS_STRING(b), PyBytes_GET_SIZE(b));
}
static PyObject *none(PyObject *m, PyObject *o) { return PyErr_NoMemory(); }
static PyMethodDef M[] = {{"errno_", errno_, METH_VARARGS}, {"own", own, METH_NOARGS}, {"noimport", noimport, METH_NOARGS}, {"warn", warn, METH_VARARGS},
    {"handled", handled, METH_NOARGS}, {"with_handled", with_handled, METH_VARARGS}, {"fetch", fetch, METH_NOARGS}, {"unraisable", unraisable, METH_O},
    {"print", print, METH_NOARGS}, {"imports", imports, METH_NOARGS}, {"missing", missing, METH_NOARGS}, {"run", run, METH_VARARGS}, {"marshal", marshal, METH_O},
    {"none", none, METH_NOARGS}, {NULL}};
static int exec(PyObject *m) {
    state *s = PyModule_GetState(m);
    if (!s || s->count || s->Error) { PyErr_SetString(PyExc_RuntimeError, "state"); return -1; }
    s->Error = PyErr_NewException("second.Error", PyExc_ValueError, NULL);
    s->Doc = PyErr_NewExceptionWithDoc("second.sub.Doc", "Its text.", Py_BuildValue("(OO)", s->Error, PyExc_KeyError), Py_BuildValue("{s:i}", "x", 3));
    if (!s->Error || !s->Doc || PyModule_AddObjectRef(m, "Error", s->Error) < 0) return -1;
    return PyModule_AddObjectRef(m, "Doc", s->Doc);
}
static PyModuleDef_Slot L[] = {{Py_mod_exec, exec}, {Py_mod_multiple_interpreters, Py_MOD_PER_INTERPRETER_GIL_SUPPORTED}, {0, NULL}};
static struct PyModuleDef D = {PyModuleDef_HEAD_INIT, "second", "Second.", sizeof(state), M, L};
PyMODINIT_FUNC PyInit_second(void) { return PyModuleDef_Init(&D); }
