/* Functions of the C API with a variable number of arguments, and those that take a va_list: enough arguments to leave the registers, integers and doubles mixed.
   gcc -shared -fPIC -I<Include> -I<folder of pyconfig.h> varargs.c -o varargs.so */
#define PY_SSIZE_T_CLEAN
#include <Python.h>
#include <stdarg.h>
#define R(n, e) static PyObject *n(PyObject *m, PyObject *a) { return e; }
#define I(x) PyLong_FromLong(x)
static PyObject *vbuild(const char *f, ...) { va_list v, w; va_start(v, f); va_copy(w, v); PyObject *a = Py_VaBuildValue(f, v), *b = Py_VaBuildValue(f, w); va_end(v); va_end(w); return Py_BuildValue("(NN)", a, b); }
static PyObject *vformat(const char *f, ...) { va_list v; va_start(v, f); PyObject *a = PyUnicode_FromFormatV(f, v); va_end(v); return a; }
static PyObject *vbytes(const char *f, ...) { va_list v; va_start(v, f); PyObject *a = PyBytes_FromFormatV(f, v); va_end(v); return a; }
static PyObject *verr(PyObject *t, const char *f, ...) { va_list v; va_start(v, f); PyObject *a = PyErr_FormatV(t, f, v); va_end(v); return a; }
static int vparse(PyObject *a, const char *f, ...) { va_list v; va_start(v, f); int r = PyArg_VaParse(a, f, v); va_end(v); return r; }
static int vkeys(PyObject *a, PyObject *k, const char *f, char **n, ...) { va_list v; va_start(v, n); int r = PyArg_VaParseTupleAndKeywords(a, k, f, n, v); va_end(v); return r; }
R(build, Py_BuildValue("(iiiiiiiiii)", 1, 2, 3, 4, 5, 6, 7, 8, 9, 10))
R(doubles, Py_BuildValue("(dddddddddddd)", .5, 1.5, 2.5, 3.5, 4.5, 5.5, 6.5, 7.5, 8.5, 9.5, 10.5, 11.5))
R(mixed, Py_BuildValue("(idLfKsnd[iz]{s:d,s:i}y#u#cCbBhHkIDOd)", -1, .25, -5000000000LL, 1.5, ~0ULL, "t", (Py_ssize_t)-7, 9.5, 3, NULL, "k", .75, "l", 8, "a\0b", (Py_ssize_t)3, L"wide", (Py_ssize_t)2, 'x', 233, -3, 200, -300, 60000, ~0UL, 4000000000U, &(Py_complex){1, 2}, m, 12.125))
R(vabuild, vbuild("(ididididididididididd)", 1, .5, 2, 1.5, 3, 2.5, 4, 3.5, 5, 4.5, 6, 5.5, 7, 6.5, 8, 7.5, 9, 8.5, 10, 9.5, 10.5))
R(few, Py_BuildValue("(OOO)", Py_BuildValue(""), Py_BuildValue("i", 5), Py_BuildValue("()")))
#define F "%d %s %5d|%-5d|%05d %x %c %p?%zd %ld %lld %lu %R %S %A %.3s %U %V %%", 1, "two", 3, 4, 5, 255, 'c', (void *)0x10, (Py_ssize_t)-6, -7L, -8LL, 9UL, a, a, a, "abcdef", s, NULL, "else"
R(format, ({ PyObject *s = PyUnicode_FromString("\xc3\xa9t\xc3\xa9"), *r = PyUnicode_FromFormat(F); Py_DECREF(s); r; }))
R(vaformat, ({ PyObject *s = PyUnicode_FromString("\xc3\xa9t\xc3\xa9"), *r = vformat(F); Py_DECREF(s); r; }))
#define B "%c %d %u %ld %lu %zd %zu %i %x %s %.2s %p %%", 'b', -1, 2U, -3L, 4UL, (Py_ssize_t)-5, (size_t)6, 7, 254, "eight", "nine", (void *)0x1a
R(bytesf, PyBytes_FromFormat(B))
R(vabytes, vbytes(B))
R(error, PyErr_Format(PyExc_ValueError, "%d %d %d %d %d %d %s %R %zd", 1, 2, 3, 4, 5, 6, "seven", a, (Py_ssize_t)9))
R(vaerror, verr(PyExc_KeyError, "%d %d %d %d %d %d %s %R %zd", 1, 2, 3, 4, 5, 6, "seven", a, (Py_ssize_t)9))
R(warn, PyErr_WarnFormat(PyExc_UserWarning, 1, "%d %s %d %d %d %d %R", 1, "b", 3, 4, 5, 6, a) ? NULL : I(0))
R(resource, PyErr_ResourceWarning(a, 1, "%d %s %d %d %d %d %R", 1, "b", 3, 4, 5, 6, a) ? NULL : I(0))
R(pack, PyTuple_Pack(9, a, m, a, m, a, m, a, m, a))
R(pack0, PyTuple_Pack(0))
R(call, PyObject_CallFunction(a, "iidddddddddds", 1, 2, .5, 1.5, 2.5, 3.5, 4.5, 5.5, 6.5, 7.5, 8.5, 9.5, "end"))
R(call1, PyTuple_Pack(3, PyObject_CallFunction(a, "O", m), PyObject_CallFunction(a, "(ii)", 1, 2), PyObject_CallFunction(a, NULL)))
R(method, PyObject_CallMethod(a, "__call__", "idsid", 1, 2.5, "x", 4, 5.5))
R(objargs, PyObject_CallFunctionObjArgs(a, a, m, a, m, a, m, a, m, Py_None, NULL))
R(objargs0, PyObject_CallFunctionObjArgs(a, NULL))
R(methargs, ({ PyObject *s = PyUnicode_FromString("__call__"), *r = PyObject_CallMethodObjArgs(a, s, a, m, a, m, a, m, a, NULL); Py_DECREF(s); r; }))
static PyObject *kept[2000];
/* many calls at once: an argument on a stack that has gone would be overwritten */
R(many, ({ long n = 0; for (int i = 0; i < 2000; i++) { PyObject *x = I(i); kept[i] = PyObject_CallFunctionObjArgs(a, x, x, x, x, x, x, x, x, x, NULL); Py_DECREF(x); if (!kept[i]) return NULL; }
  for (int i = 0; i < 2000; i++) { n += PyTuple_GET_SIZE(kept[i]) == 9 && PyLong_AsLong(PyTuple_GET_ITEM(kept[i], 8)) == i; Py_DECREF(kept[i]); } I(n); }))
#define V int i = -1, p = 0; double d = 0; float f = 0; const char *s = "", *z = "", *y = ""; Py_ssize_t n = 0, l = 0; long long L = 0; unsigned long long K = 0; unsigned char b = 0; short h = 0; PyObject *o = Py_None, *t = Py_None; int c = 0; Py_complex D = {0, 0}; long g = 0
#define A &i, &d, &f, &s, &z, &n, &L, &K, &b, &h, &o, &PyList_Type, &t, &c, &p, &D, &g, &y, &l
#define O Py_BuildValue("iddsznLKbhOOCiDly#", i, d, f, s, z, n, L, K, b, h, o, t, c, p, &D, g, y, l)
#define P "idfsznLKbhOO!CpDly#:name"
R(parse, ({ V; PyArg_ParseTuple(a, P, A) ? O : NULL; }))
R(vaparse, ({ V; vparse(a, P, A) ? O : NULL; }))
static char *names[] = {"i", "d", "f", "s", "z", "n", "L", "K", "b", "h", "o", "t", "c", "p", "D", "g", "y", NULL};
#define Q "i|dfsznLKbhOO!CpDly#:name"
static PyObject *keys(PyObject *m, PyObject *a, PyObject *k) { V; c = 'x'; return PyArg_ParseTupleAndKeywords(a, k, Q, names, A) ? O : NULL; }
static PyObject *vakeys(PyObject *m, PyObject *a, PyObject *k) { V; c = 'x'; return vkeys(a, k, Q, names, A) ? O : NULL; }
static int twice(PyObject *o, void *p) { long v = PyLong_AsLong(o); if (v == -1 && PyErr_Occurred()) return 0; *(long *)p = 2 * v; return 1; }
R(conv, ({ long x[8]; PyArg_ParseTuple(a, "O&O&O&(O&O&)O&O&O&", twice, x, twice, x + 1, twice, x + 2, twice, x + 3, twice, x + 4, twice, x + 5, twice, x + 6, twice, x + 7) ? Py_BuildValue("llllllll", x[0], x[1], x[2], x[3], x[4], x[5], x[6], x[7]) : NULL; }))
R(unpack, ({ PyObject *x[9] = {0}; int r = PyArg_UnpackTuple(a, "un", 2, 9, x, x + 1, x + 2, x + 3, x + 4, x + 5, x + 6, x + 7, x + 8), k = 0; while (r && k < 9 && x[k]) k++; r ? Py_BuildValue("iOO", k, x[0], x[k - 1]) : NULL; }))
R(out, ({ PySys_WriteStdout("%d %s %d %d %d %d %.2f %.2f\n", 1, "two", 3, 4, 5, 6, 7.25, 8.5); PySys_FormatStdout("%d %R %d %d %d %d %S\n", 1, a, 3, 4, 5, 6, a); I(0); }))
R(print, ({ char b[90]; int r = PyOS_snprintf(b, sizeof b, "%d %.1f %s %d %d %d %d %.1f", 1, 2.5, "x", 4, 5, 6, 7, 8.5); Py_BuildValue("is", r, b); }))
#define M(n, f) {#n, (PyCFunction)(void (*)(void))n, f, 0}
static PyMethodDef defs[] = {M(build, METH_O), M(doubles, METH_O), M(mixed, METH_O), M(vabuild, METH_O), M(few, METH_O), M(format, METH_O), M(vaformat, METH_O), M(bytesf, METH_O), M(vabytes, METH_O), M(error, METH_O), M(vaerror, METH_O), M(warn, METH_O), M(resource, METH_O),
  M(pack, METH_O), M(pack0, METH_O), M(call, METH_O), M(call1, METH_O), M(method, METH_O), M(objargs, METH_O), M(objargs0, METH_O), M(methargs, METH_O), M(many, METH_O), M(parse, METH_VARARGS), M(vaparse, METH_VARARGS), M(keys, METH_VARARGS | METH_KEYWORDS), M(vakeys, METH_VARARGS | METH_KEYWORDS),
  M(conv, METH_VARARGS), M(unpack, METH_VARARGS), M(out, METH_O), M(print, METH_O), {0}};
static struct PyModuleDef def = {PyModuleDef_HEAD_INIT, "varargs", 0, -1, defs};
PyMODINIT_FUNC PyInit_varargs(void) { return PyModule_Create(&def); }
