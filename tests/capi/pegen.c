/* What CPython's own parser asks of the interpreter when it is compiled into a module (`test_peg_generator`): arenas, tokens, escapes, the constant
   objects of `_PyRuntime`. With the internal headers. */
#define Py_BUILD_CORE_MODULE 1
#include <Python.h>
#include "internal/pycore_pyarena.h"
#include "internal/pycore_token.h"
#include "internal/pycore_runtime.h"
#include "internal/pycore_global_objects.h"
#include "internal/pycore_global_strings.h"
#include "internal/pycore_pystate.h"
#include "internal/pycore_interp.h"
#include "internal/pycore_bytesobject.h"
#include "internal/pycore_unicodeobject.h"
#include "internal/pycore_fileutils.h"
#include "internal/pycore_long.h"

extern PyAPI_FUNC(char *) _Py_UniversalNewlineFgetsWithSize(char *, int, FILE *, PyObject *, size_t *);

/* arena(sizes, objects): are the places apart, aligned and ours? */
static PyObject *arena(PyObject *m, PyObject *args)
{
    PyObject *sizes, *objects;
    if (!PyArg_ParseTuple(args, "O!O!", &PyList_Type, &sizes, &PyList_Type, &objects)) return NULL;
    PyArena *a = _PyArena_New();
    if (!a) return NULL;
    Py_ssize_t n = PyList_GET_SIZE(sizes), bad = 0;
    unsigned char **p = PyMem_Calloc(n, sizeof(*p));
    for (Py_ssize_t i = 0; i < n; i++) {
        size_t k = PyLong_AsSize_t(PyList_GET_ITEM(sizes, i));
        if (!(p[i] = _PyArena_Malloc(a, k))) { PyMem_Free(p); _PyArena_Free(a); return NULL; }
        if ((size_t)p[i] % 8) bad++;
        memset(p[i], (int)(i % 251), k);
    }
    for (Py_ssize_t i = 0; i < n; i++) {
        size_t k = PyLong_AsSize_t(PyList_GET_ITEM(sizes, i));
        for (size_t j = 0; j < k; j++) if (p[i][j] != i % 251) { bad++; break; }
    }
    PyMem_Free(p);
    /* the references of the list go to the arena */
    while (PyList_GET_SIZE(objects)) {
        PyObject *o = Py_NewRef(PyList_GET_ITEM(objects, 0));
        if (PyList_SetSlice(objects, 0, 1, NULL) < 0 || _PyArena_AddPyObject(a, o) < 0) { Py_DECREF(o); _PyArena_Free(a); return NULL; }
    }
    PySys_WriteStdout("freed\n");
    _PyArena_Free(a);
    return PyLong_FromSsize_t(bad);
}
static PyObject *token(PyObject *m, PyObject *s)
{
    Py_ssize_t n;
    const char *c = PyUnicode_AsUTF8AndSize(s, &n);
    if (!c) return NULL;
    return PyLong_FromLong(n == 1 ? _PyToken_OneChar(c[0]) : n == 2 ? _PyToken_TwoChars(c[0], c[1]) : _PyToken_ThreeChars(c[0], c[1], c[2]));
}
static PyObject *token_end(PyObject *m, PyObject *x) { return PyLong_FromLong(_PyToken_TwoChars('<', EOF)); }

static PyObject *where(const char *s, const char *p) { if (!p) Py_RETURN_NONE; return PyLong_FromSsize_t(p - s); }
static PyObject *escape_bytes(PyObject *m, PyObject *args)
{
    const char *s, *errors = NULL, *at;
    Py_ssize_t n;
    int c;
    if (!PyArg_ParseTuple(args, "y#|z", &s, &n, &errors)) return NULL;
    PyObject *r = _PyBytes_DecodeEscape2(s, n, errors, &c, &at);
    return r ? Py_BuildValue("NiN", r, c, where(s, at)) : NULL;
}
static PyObject *escape_text(PyObject *m, PyObject *args)
{
    const char *s, *errors = NULL, *at;
    Py_ssize_t n, used = -7;
    int c, part = 0;
    if (!PyArg_ParseTuple(args, "y#|zp", &s, &n, &errors, &part)) return NULL;
    PyObject *r = _PyUnicode_DecodeUnicodeEscapeInternal2(s, n, errors, part ? &used : NULL, &c, &at);
    return r ? Py_BuildValue("NniN", r, used, c, where(s, at)) : NULL;
}
static PyObject *scan(PyObject *m, PyObject *s) { return PyLong_FromSsize_t(_PyUnicode_ScanIdentifier(s)); }
static PyObject *intern(PyObject *m, PyObject *args)
{
    PyInterpreterState *interp = _PyInterpreterState_GET();
    PyObject *a = PyUnicode_FromString("a text of pegen.c"), *b = PyUnicode_FromString("a text of pegen.c"), *c = PyUnicode_FromString("another text of pegen.c");
    int apart = a != b;
    _PyUnicode_InternMortal(interp, &a);
    _PyUnicode_InternMortal(interp, &b);
    _PyUnicode_InternImmortal(interp, &c);
    return Py_BuildValue("iiiNNN", apart, a == b, _Py_IsImmortal(c), a, b, c);
}
static PyObject *lines(PyObject *m, PyObject *args)
{
    PyObject *path, *r = PyList_New(0);
    int size;
    char buf[256];
    size_t n;
    if (!PyArg_ParseTuple(args, "Oi", &path, &size)) return NULL;
    FILE *f = _Py_fopen_obj(path, "rb");
    if (!f) return NULL;
    while (_Py_UniversalNewlineFgetsWithSize(buf, size, f, NULL, &n)) {
        PyObject *o = PyBytes_FromStringAndSize(buf, n);
        if (buf[n]) PyErr_SetString(PyExc_ValueError, "no zero at the end");
        if (PyErr_Occurred() || PyList_Append(r, o) < 0) return NULL;
        Py_DECREF(o);
    }
    rewind(f);
    errno = 0;
    char *none = _Py_UniversalNewlineFgetsWithSize(buf, size, f, path, &n);
    int e = errno;
    fclose(f);
    return Py_BuildValue("NiO", r, none != NULL, e == ENXIO ? Py_True : Py_False);
}
static PyObject *dup_(PyObject *m, PyObject *o)
{
    int fd = _Py_dup(PyLong_AsLong(o));
    return fd < 0 ? NULL : PyLong_FromLong(fd);
}
static PyObject *threads(PyObject *m, PyObject *x)
{
    return PyBool_FromLong(_PyThreadState_GetCurrent() == PyThreadState_Get() && _PyInterpreterState_GET() == PyInterpreterState_Get()
                           && _PyRuntime.interpreters.main == PyInterpreterState_Main() && _PyRuntime.initialized && _PyRuntime.core_initialized);
}
/* The constant objects. */
static PyObject *constants(PyObject *m, PyObject *o)
{
    _Py_DECLARE_STR(empty, "");
    _Py_DECLARE_STR(list_err, "list index out of range");
    PyObject *l = PyList_New(0);
#define ADD(x) if (PyList_Append(l, (PyObject *)(x)) < 0) return NULL
    ADD(&_Py_ID(CANCELLED)); ADD(&_Py_ID(readline)); ADD(&_Py_ID(zdict)); ADD(&_Py_STR(empty)); ADD(&_Py_STR(list_err)); ADD(&_Py_STR(utf_8));
    for (int i = 0; i < 256; i++) ADD(_Py_LATIN1_CHR(i));
    for (int i = 0; i < 262; i++) ADD(&_Py_SINGLETON(small_ints)[i]);
    ADD(_PyLong_GetZero()); ADD(_PyLong_GetOne());
    ADD(&_Py_SINGLETON(bytes_empty));
    for (int i = 0; i < 256; i++) ADD(&_Py_SINGLETON(bytes_characters)[i]);
    ADD(&_Py_SINGLETON(tuple_empty));
    return l;
}
static PyObject *uses(PyObject *m, PyObject *o)
{
    PyObject *name = &_Py_ID(readline), *d = PyDict_New();
    Py_ssize_t n;
    if (!d || PyDict_SetItem(d, name, _PyLong_GetOne()) < 0 || PyDict_SetItem(d, &_Py_ID(real), name) < 0) return NULL;
    PyObject *line = PyObject_CallMethodNoArgs(o, name), *get = PyObject_GetAttr(o, name);
    if (!line || !get) return NULL;
    Py_DECREF(get);
    PyObject *t = PyTuple_Pack(3, name, &_Py_SINGLETON(tuple_empty), _PyLong_GetZero());
    PyObject *sum = PyUnicode_Concat(name, &_Py_ID(real));
    const char *text = PyUnicode_AsUTF8AndSize(_Py_LATIN1_CHR(0xe9), &n), *id = PyUnicode_AsUTF8(name);
    return Py_BuildValue("NNNNOsnsii", line, d, t, sum, PyDict_GetItemWithError(d, name), text, n, id, (int)PyObject_IsTrue(&_Py_ID(real)),
                         PyUnicode_Compare(name, &_Py_ID(real)));
}
static PyObject *dummy(PyObject *m, PyObject *x)
{
    expr_ty e = &_PyRuntime.parser.dummy_name;
    return Py_BuildValue("OOiiiiii", e->kind == Name_kind ? Py_True : Py_False, e->v.Name.id, e->v.Name.ctx == Load, e->lineno, e->col_offset, e->end_lineno,
                         e->end_col_offset, _PyRuntime.main_thread == PyThread_get_thread_ident());
}

static PyMethodDef funcs[] = {
    {"arena", arena, METH_VARARGS}, {"token", token, METH_O}, {"token_end", token_end, METH_NOARGS}, {"escape_bytes", escape_bytes, METH_VARARGS},
    {"escape_text", escape_text, METH_VARARGS}, {"scan", scan, METH_O}, {"intern", intern, METH_NOARGS}, {"lines", lines, METH_VARARGS},
    {"dup", dup_, METH_O}, {"threads", threads, METH_NOARGS}, {"constants", constants, METH_NOARGS}, {"uses", uses, METH_O}, {"dummy", dummy, METH_NOARGS},
    {NULL}};
static struct PyModuleDef def = {PyModuleDef_HEAD_INIT, "pegen", NULL, -1, funcs};
PyMODINIT_FUNC PyInit_pegen(void) { return PyModule_Create(&def); }
