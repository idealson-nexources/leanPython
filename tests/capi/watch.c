/* Watchers of dicts, functions and code objects: each calls a function of Python with what it was told; one that raises, others that write into the dict that
they are told of. */
#include <Python.h>

#define N 4
static PyObject *tell[3][N];
static int ids[3][N];
/* What was watched, by address: a dict that ends must come with the address that it had. */
static struct { void *p; PyObject *label; } seen[64];
static int nseen;

static PyObject *label(void *p)
{
    for (int i = nseen - 1; i >= 0; i--)
        if (seen[i].p == p) {
            PyObject *l = seen[i].label;
            seen[i].p = 0;
            return l;
        }
    return PyUnicode_FromString("?");
}
static int said(PyObject *f, int event, PyObject *o, PyObject *a, PyObject *b)
{
    if (!f) return 0;
    PyObject *r = PyObject_CallFunction(f, "iOOO", event, o, a ? a : Py_None, b ? b : Py_None);
    if (!r) return -1;
    Py_DECREF(r);
    return 0;
}
static int on_dict(int i, PyDict_WatchEvent event, PyObject *d, PyObject *k, PyObject *v)
{
    if (event != PyDict_EVENT_DEALLOCATED) return said(tell[0][i], event, d, k, v);
    if (Py_REFCNT(d) < 1 || !PyDict_Check(d)) Py_FatalError("not a dict any more");
    PyObject *l = label(d);
    int r = said(tell[0][i], event, l, k, v);
    Py_DECREF(l);
    return r;
}
static int on_func(int i, PyFunction_WatchEvent event, PyFunctionObject *f, PyObject *v)
{
    if (event != PyFunction_EVENT_DESTROY) return said(tell[1][i], event, (PyObject *)f, v, NULL);
    if (Py_REFCNT(f) < 1 || !PyFunction_Check(f)) Py_FatalError("not a function any more");
    PyObject *l = label(f), *id = PyObject_CallMethod(PyImport_AddModule("builtins"), "id", "O", f);
    int r = id ? said(tell[1][i], event, l, f->func_qualname, id) : -1;
    Py_XDECREF(id);
    Py_DECREF(l);
    return r;
}
static int on_code(int i, PyCodeEvent event, PyCodeObject *c)
{
    PyObject *t = Py_BuildValue("OOi", c->co_filename, c->co_qualname, c->co_firstlineno);
    if (!t) return -1;
    PyObject *l = event == PY_CODE_EVENT_DESTROY ? label(c) : Py_NewRef(Py_None);
    int r = said(tell[2][i], event, l, t, NULL);
    Py_DECREF(l);
    Py_DECREF(t);
    return r;
}
#define FOR(i) \
    static int dict##i(PyDict_WatchEvent e, PyObject *d, PyObject *k, PyObject *v) { return on_dict(i, e, d, k, v); } \
    static int func##i(PyFunction_WatchEvent e, PyFunctionObject *f, PyObject *v) { return on_func(i, e, f, v); } \
    static int code##i(PyCodeEvent e, PyCodeObject *c) { return on_code(i, e, c); }
FOR(0) FOR(1) FOR(2) FOR(3)
static PyDict_WatchCallback dicts[N] = {dict0, dict1, dict2, dict3};
static PyFunction_WatchCallback funcs[N] = {func0, func1, func2, func3};
static PyCode_WatchCallback codes[N] = {code0, code1, code2, code3};

static PyObject *add(PyObject *self, PyObject *args)
{
    int kind, i;
    PyObject *f;
    if (!PyArg_ParseTuple(args, "iiO", &kind, &i, &f)) return NULL;
    int id = kind == 0 ? PyDict_AddWatcher(dicts[i]) : kind == 1 ? PyFunction_AddWatcher(funcs[i]) : PyCode_AddWatcher(codes[i]);
    if (id < 0) return NULL;
    Py_XSETREF(tell[kind][i], Py_NewRef(f));
    ids[kind][i] = id;
    return PyLong_FromLong(id);
}
static PyObject *clear(PyObject *self, PyObject *args)
{
    int kind, i;
    if (!PyArg_ParseTuple(args, "ii", &kind, &i)) return NULL;
    int id = ids[kind][i];
    if ((kind == 0 ? PyDict_ClearWatcher(id) : kind == 1 ? PyFunction_ClearWatcher(id) : PyCode_ClearWatcher(id)) < 0) return NULL;
    Py_CLEAR(tell[kind][i]);
    Py_RETURN_NONE;
}
static PyObject *clear_id(PyObject *self, PyObject *args)
{
    int kind, id;
    if (!PyArg_ParseTuple(args, "ii", &kind, &id)) return NULL;
    if ((kind == 0 ? PyDict_ClearWatcher(id) : kind == 1 ? PyFunction_ClearWatcher(id) : PyCode_ClearWatcher(id)) < 0) return NULL;
    Py_RETURN_NONE;
}
static PyObject *watch(PyObject *self, PyObject *args)
{
    int id;
    PyObject *d;
    if (!PyArg_ParseTuple(args, "iO", &id, &d) || PyDict_Watch(id, d) < 0) return NULL;
    Py_RETURN_NONE;
}
static PyObject *unwatch(PyObject *self, PyObject *args)
{
    int id;
    PyObject *d;
    if (!PyArg_ParseTuple(args, "iO", &id, &d) || PyDict_Unwatch(id, d) < 0) return NULL;
    Py_RETURN_NONE;
}
/* note(object, label): the address without a reference */
static PyObject *note(PyObject *self, PyObject *args)
{
    PyObject *o, *l;
    if (!PyArg_ParseTuple(args, "OO", &o, &l)) return NULL;
    if (nseen == 64) nseen = 0;
    seen[nseen].p = o;
    seen[nseen++].label = Py_NewRef(l);
    Py_RETURN_NONE;
}
/* Writes made by C. */
static PyObject *writes(PyObject *self, PyObject *args)
{
    PyObject *d, *o;
    if (!PyArg_ParseTuple(args, "OO", &d, &o)) return NULL;
    PyObject *one = PyLong_FromLong(1), *k = PyUnicode_FromString("k");
    PyDict_SetItemString(d, "a", one);
    PyDict_SetItem(d, k, one);
    PyDict_SetItem(d, k, one);
    PyDict_SetItem(d, k, k);
    PyDict_SetDefault(d, k, one);
    PyDict_SetDefault(d, one, k);
    PyDict_DelItemString(d, "a");
    PyDict_DelItem(d, k);
    if (PyDict_DelItem(d, k) == 0) return NULL;
    PyErr_Clear();
    PyDict_Merge(d, o, 0);
    PyDict_Merge(d, o, 1);
    PyDict_Clear(d);
    PyDict_Clear(d);
    PyDict_Update(d, o);
    Py_DECREF(one);
    Py_DECREF(k);
    if (PyErr_Occurred()) return NULL;
    Py_RETURN_NONE;
}
static PyObject *newcode(PyObject *self, PyObject *args)
{
    const char *file, *name;
    int line;
    if (!PyArg_ParseTuple(args, "ssi", &file, &name, &line)) return NULL;
    return (PyObject *)PyCode_NewEmpty(file, name, line);
}
static PyObject *defaults(PyObject *self, PyObject *args)
{
    PyObject *f, *d, *k;
    if (!PyArg_ParseTuple(args, "OOO", &f, &d, &k) || PyFunction_SetDefaults(f, d) < 0 || PyFunction_SetKwDefaults(f, k) < 0) return NULL;
    Py_RETURN_NONE;
}
static PyObject *newfunc_(PyObject *self, PyObject *args)
{
    PyObject *c, *g;
    if (!PyArg_ParseTuple(args, "OO", &c, &g)) return NULL;
    return PyFunction_New(c, g);
}
static PyMethodDef methods[] = {
    {"add", add, METH_VARARGS}, {"clear", clear, METH_VARARGS}, {"clear_id", clear_id, METH_VARARGS}, {"watch", watch, METH_VARARGS}, {"unwatch", unwatch, METH_VARARGS},
    {"note", note, METH_VARARGS}, {"writes", writes, METH_VARARGS}, {"newcode", newcode, METH_VARARGS}, {"defaults", defaults, METH_VARARGS},
    {"newfunc", newfunc_, METH_VARARGS}, {0}};
static struct PyModuleDef module = {PyModuleDef_HEAD_INIT, "watch", 0, -1, methods};
PyMODINIT_FUNC PyInit_watch(void) { return PyModule_Create(&module); }
