/* Private functions that CPython exports and its `_testinternalcapi` uses: hash tables of C, names for the system, distance between two names, calls that an
   interpreter has to make, `PyConfig` as a dict, stages of the compiler. With the internal headers. */
#define Py_BUILD_CORE_MODULE 1
#include <Python.h>
#include "interpreteridobject.h"
#include "internal/pycore_hashtable.h"
#include "internal/pycore_fileutils.h"
#include "internal/pycore_pyerrors.h"
#include "internal/pycore_ceval.h"
#include "internal/pycore_initconfig.h"
#include "internal/pycore_interp.h"
#include "internal/pycore_compile.h"

/* ---- hash tables */
static long blocks, keys_ended, values_ended;
static void *mine_malloc(size_t n) { blocks++; return malloc(n); }
static void mine_free(void *p) { if (p) blocks--; free(p); }
static void key_end(void *k) { keys_ended++; }
static void value_end(void *v) { values_ended++; }
static Py_uhash_t few(const void *k) { return (size_t)k % 7; }
static int by_ten(const void *a, const void *b) { return (size_t)a / 10 == (size_t)b / 10; }
static int walk(_Py_hashtable_t *t, const void *k, const void *v, void *list)
{
    PyObject *x = Py_BuildValue("nn", (Py_ssize_t)k, (Py_ssize_t)v);
    int r = PyList_Append(list, x);
    Py_DECREF(x);
    return r < 0 ? r : PyList_GET_SIZE((PyObject *)list) >= 1000 ? 5 : 0;
}
#define NOTE(...) do { PyObject *x_ = Py_BuildValue(__VA_ARGS__); PyList_Append(out, x_); Py_DECREF(x_); } while (0)
static PyObject *table(PyObject *m, PyObject *args)
{
    int odd; Py_ssize_t n;
    if (!PyArg_ParseTuple(args, "in", &odd, &n)) return NULL;
    PyObject *out = PyList_New(0), *seen = PyList_New(0);
    blocks = keys_ended = values_ended = 0;
    _Py_hashtable_allocator_t alloc = {mine_malloc, mine_free};
    _Py_hashtable_t *t = odd ? _Py_hashtable_new_full(few, by_ten, key_end, value_end, &alloc)
                             : _Py_hashtable_new(_Py_hashtable_hash_ptr, _Py_hashtable_compare_direct);
    int step = odd ? 70 : 24;
    NOTE("nnn", _Py_hashtable_len(t), _Py_hashtable_size(t), t->nbuckets);
    for (Py_ssize_t i = 1; i <= n; i++) if (_Py_hashtable_set(t, (void *)(i * step), (void *)(i * i))) return NULL;
    NOTE("nnnl", _Py_hashtable_len(t), _Py_hashtable_size(t), t->nbuckets, blocks);
    for (Py_ssize_t i = 0; i <= n + 1; i += 1 + n / 20) {
        void *k = (void *)(i * step + (odd ? 7 : 0));
        _Py_hashtable_entry_t *e = _Py_hashtable_get_entry(t, k);
        NOTE("nn", (Py_ssize_t)_Py_hashtable_get(t, k), e ? (Py_ssize_t)e->key : (Py_ssize_t)-1);
    }
    NOTE("i", _Py_hashtable_foreach(t, walk, seen));
    NOTE("O", seen);
    for (Py_ssize_t i = 1; i <= n; i++) if (i % 9) NOTE("nn", (Py_ssize_t)_Py_hashtable_steal(t, (void *)(i * step)), t->nbuckets);
    NOTE("n", (Py_ssize_t)_Py_hashtable_steal(t, (void *)(size_t)step));
    PyList_SetSlice(seen, 0, PyList_GET_SIZE(seen), NULL);
    _Py_hashtable_foreach(t, walk, seen);
    NOTE("Onlll", seen, _Py_hashtable_len(t), blocks, keys_ended, values_ended);
    if (n % 2) { _Py_hashtable_clear(t); NOTE("nnlll", _Py_hashtable_len(t), t->nbuckets, blocks, keys_ended, values_ended); }
    _Py_hashtable_destroy(t);
    NOTE("lll", blocks, keys_ended, values_ended);
    Py_DECREF(seen);
    return out;
}

/* ---- names */
static PyObject *normpath(PyObject *m, PyObject *args)
{
    PyObject *s; int sized;
    if (!PyArg_ParseTuple(args, "Up", &s, &sized)) return NULL;
    Py_ssize_t n;
    wchar_t *w = PyUnicode_AsWideCharString(s, &n), *r = _Py_normpath(w, sized ? n : -1);
    PyObject *t = Py_BuildValue("Nn", PyUnicode_FromWideChar(r, sized && !n ? 0 : -1), (Py_ssize_t)(r - w));
    PyMem_Free(w);
    return t;
}
static PyObject *encode(PyObject *m, PyObject *args)
{
    PyObject *s; const char *errors = NULL; int current = 0;
    if (!PyArg_ParseTuple(args, "U|zi", &s, &errors, &current)) return NULL;
    wchar_t *w = PyUnicode_AsWideCharString(s, NULL);
    char *out = NULL; const char *why = "none"; size_t at = 999;
    int r = _Py_EncodeLocaleEx(w, &out, &at, &why, current, _Py_GetErrorHandler(errors));
    PyMem_Free(w);
    PyObject *t = Py_BuildValue("iyns", r, out, (Py_ssize_t)at, why);
    PyMem_RawFree(out);
    return t;
}
static PyObject *decode(PyObject *m, PyObject *args)
{
    const char *s, *errors = NULL; int current = 0;
    if (!PyArg_ParseTuple(args, "y|zi", &s, &errors, &current)) return NULL;
    wchar_t *out = NULL; const char *why = "none"; size_t n = 999;
    int r = _Py_DecodeLocaleEx(s, &out, &n, &why, current, _Py_GetErrorHandler(errors));
    PyObject *t = Py_BuildValue("iNns", r, out ? PyUnicode_FromWideChar(out, n) : Py_NewRef(Py_None), (Py_ssize_t)n, why);
    PyMem_RawFree(out);
    return t;
}
static PyObject *handler(PyObject *m, PyObject *args)
{
    const char *s;
    if (!PyArg_ParseTuple(args, "z", &s)) return NULL;
    return PyLong_FromLong(_Py_GetErrorHandler(s));
}
static PyObject *cost(PyObject *m, PyObject *args)
{
    PyObject *a, *b; Py_ssize_t most = -1;
    if (!PyArg_ParseTuple(args, "UU|n", &a, &b, &most)) return NULL;
    Py_ssize_t r = _Py_UTF8_Edit_Cost(a, b, most);
    return r == -1 ? NULL : PyLong_FromSsize_t(r);
}

/* ---- calls to make */
static int make(void *f)
{
    PyObject *r = PyObject_CallNoArgs(f);
    Py_DECREF((PyObject *)f);
    Py_XDECREF(r);
    return r ? 0 : -1;
}
static PyObject *pending(PyObject *m, PyObject *f)
{
    PyInterpreterState *i = PyInterpreterState_Get();
    int r;
    Py_INCREF(f);
    Py_BEGIN_ALLOW_THREADS
    r = _PyEval_AddPendingCall(i, make, f, 0);
    Py_END_ALLOW_THREADS
    if (r < 0) Py_DECREF(f);
    return PyLong_FromLong(r);
}
static int count(void *p) { ++*(int *)p; return 0; }
/* how many fit, before any is made */
static PyObject *fill(PyObject *m, PyObject *x)
{
    static int made;
    PyInterpreterState *i = PyInterpreterState_Get();
    int n = 0;
    while (n < 100 && _PyEval_AddPendingCall(i, count, &made, 0) == 0) n++;
    return PyLong_FromLong(n);
}
static PyObject *lookup(PyObject *m, PyObject *id)
{
    PyInterpreterState *i = _PyInterpreterID_LookUp(id);
    return i ? PyBool_FromLong(i == PyInterpreterState_Get()) : NULL;
}

/* ---- settings */
static PyObject *config(PyObject *m, PyObject *change)
{
    PyConfig c;
    PyConfig_InitIsolatedConfig(&c);
    PyObject *all = _Py_GetConfigsAsDict(), *r = NULL;
    PyObject *d = all ? PyDict_Copy(PyDict_GetItemString(all, "config")) : NULL;
    Py_XDECREF(all);
    if (d && PyDict_Update(d, change) == 0 && _PyConfig_FromDict(&c, d) == 0) r = _PyConfig_AsDict(&c);
    Py_XDECREF(d);
    PyConfig_Clear(&c);
    return r;
}
static PyObject *configs(PyObject *m, PyObject *x) { return _Py_GetConfigsAsDict(); }

static PyObject *isolated(PyObject *m, PyObject *x)
{
    PyConfig c;
    PyConfig_InitIsolatedConfig(&c);
    PyObject *d = _PyConfig_AsDict(&c);
    PyConfig_Clear(&c);
    return d;
}

/* ---- stages of the compiler */
static PyObject *codegen(PyObject *m, PyObject *args)
{
    PyObject *ast; int optimize, mode;
    if (!PyArg_ParseTuple(args, "Oii", &ast, &optimize, &mode)) return NULL;
    PyObject *name = PyUnicode_FromString("<file>"), *r = _PyCompile_CodeGen(ast, name, NULL, optimize, mode);
    Py_DECREF(name);
    return r;
}
static PyObject *optimize(PyObject *m, PyObject *args)
{
    PyObject *i, *k; int n;
    if (!PyArg_ParseTuple(args, "OOi", &i, &k, &n)) return NULL;
    return _PyCompile_OptimizeCfg(i, k, n);
}
static PyObject *assemble(PyObject *m, PyObject *args)
{
    PyObject *i, *f; int argc, line; _PyCompile_CodeUnitMetadata u;
    if (!PyArg_ParseTuple(args, "OO(OOOOOOOO)ii", &f, &i, &u.u_name, &u.u_qualname, &u.u_consts, &u.u_names, &u.u_varnames, &u.u_cellvars, &u.u_freevars,
                          &u.u_fasthidden, &argc, &line)) return NULL;
    u.u_argcount = argc; u.u_posonlyargcount = u.u_kwonlyargcount = 0; u.u_firstlineno = line;
    return (PyObject *)_PyCompile_Assemble(&u, f, i);
}

static PyMethodDef methods[] = {
    {"table", table, METH_VARARGS}, {"normpath", normpath, METH_VARARGS}, {"encode", encode, METH_VARARGS}, {"decode", decode, METH_VARARGS},
    {"handler", handler, METH_VARARGS}, {"cost", cost, METH_VARARGS}, {"pending", pending, METH_O}, {"fill", fill, METH_NOARGS}, {"lookup", lookup, METH_O},
    {"config", config, METH_O}, {"configs", configs, METH_NOARGS}, {"isolated", isolated, METH_NOARGS}, {"codegen", codegen, METH_VARARGS}, {"optimize", optimize, METH_VARARGS},
    {"assemble", assemble, METH_VARARGS}, {NULL}};
static struct PyModuleDef def = {PyModuleDef_HEAD_INIT, "internal", NULL, -1, methods};
PyMODINIT_FUNC PyInit_internal(void) { return PyModule_Create(&def); }
