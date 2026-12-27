/* Objects that a function of the C API makes, and that C code still changes before it shows them: the value is the one that the block has in the end.
   Of texts and bytes, those that C code may change (Capi/README.md): not the results of other functions, which CPython says never to change. */
#include <Python.h>
#define NEW(name, make, change) static PyObject *name(PyObject *m, PyObject *a) { PyObject *o = make; if (!o) return NULL; change; return o; }
#define FLIP(o) ((PyLongObject *)(o))->long_value.lv_tag ^= 2
#define DIGIT(o) ((PyLongObject *)(o))->long_value.ob_digit[0] ^= 5
static PyObject *lng_new(int n) { PyLongObject *o = _PyLong_New(n); if (o) for (int i = 0; i < n; i++) o->long_value.ob_digit[i] = i + 7; return (PyObject *)o; }
static const unsigned char some[12] = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12};
/* numbers */
NEW(int_new1, lng_new(1), FLIP(o)) NEW(int_new2, lng_new(2), FLIP(o)) NEW(int_new4, lng_new(4), FLIP(o); DIGIT(o))
NEW(int_copy, _PyLong_Copy((PyLongObject *)a), if (Py_REFCNT(o) == 1) FLIP(o)) NEW(int_copy_digit, _PyLong_Copy((PyLongObject *)a), if (Py_REFCNT(o) == 1) DIGIT(o))
NEW(int_copy_last, _PyLong_Copy((PyLongObject *)a), if (Py_REFCNT(o) == 1) ((PyLongObject *)o)->long_value.ob_digit[Py_ABS(((PyLongObject *)o)->long_value.lv_tag >> 3) - 1] ^= 1)
NEW(int_bytes, _PyLong_FromByteArray(some, 5, 1, 0), FLIP(o)) NEW(int_bytes12, _PyLong_FromByteArray(some, 12, 1, 0), FLIP(o))
NEW(int_long, PyLong_FromLong(123456), FLIP(o)) NEW(int_llong, PyLong_FromLongLong(1LL << 40), FLIP(o); DIGIT(o)) NEW(int_ull, PyLong_FromUnsignedLongLong(~0ULL), FLIP(o))
NEW(int_text, PyLong_FromString("99999999999999999999", NULL, 10), FLIP(o)) NEW(int_double, PyLong_FromDouble(1e15), FLIP(o); DIGIT(o)) NEW(int_neg, PyNumber_Negative(a), FLIP(o))
NEW(int_add, PyNumber_Add(a, a), FLIP(o)) NEW(int_shift, PyNumber_Lshift(a, a), FLIP(o))
NEW(float_new, PyFloat_FromDouble(2.5), ((PyFloatObject *)o)->ob_fval = 7.25) NEW(float_add, PyNumber_Add(a, a), ((PyFloatObject *)o)->ob_fval = -1.5)
NEW(complex_new, PyComplex_FromDoubles(1, 2), ((PyComplexObject *)o)->cval.imag = 7) NEW(complex_add, PyNumber_Add(a, a), ((PyComplexObject *)o)->cval.real = 9)
/* read by Python code, and changed after */
static PyObject *later(PyObject *m, PyObject *f) {
  PyObject *l = PyList_New(0), *o[] = {PyLong_FromLong(123456), PyLong_FromLongLong(1LL << 40), _PyLong_FromByteArray(some, 12, 1, 0), PyFloat_FromDouble(2.5), PyComplex_FromDoubles(1, 2)};
  for (int i = 0; i < 5; i++) { PyObject *r = PyObject_CallOneArg(f, o[i]); PyList_Append(l, r); Py_DECREF(r);
    if (i < 3) FLIP(o[i]); else if (i == 3) ((PyFloatObject *)o[i])->ob_fval = 4; else ((PyComplexObject *)o[i])->cval.real = 4;
    r = PyObject_CallOneArg(f, o[i]); PyList_Append(l, r); Py_DECREF(r); Py_DECREF(o[i]); }
  return l; }
/* bytes */
#define B(o) PyBytes_AS_STRING(o)[2] = '!'
NEW(bytes_null, PyBytes_FromStringAndSize(NULL, 5), memcpy(PyBytes_AS_STRING(o), "abcde", 5)) NEW(bytes_size, PyBytes_FromStringAndSize("abcde", 5), B(o)) NEW(bytes_string, PyBytes_FromString("abcde"), B(o))
 NEW(bytes_utf8, PyUnicode_AsUTF8String(a), B(o)) NEW(bytes_ascii, PyUnicode_AsASCIIString(a), B(o)) NEW(bytes_latin1, PyUnicode_AsLatin1String(a), B(o))
static PyObject *bytes_resize(PyObject *m, PyObject *a) {
  PyObject *l = PyList_New(0); for (int n = 3; n < 40; n += 17) for (int seen = 0; seen < 2; seen++) {
    PyObject *o = PyBytes_FromStringAndSize("abcdefgh", 8); if (_PyBytes_Resize(&o, n)) return NULL;
    memset(PyBytes_AS_STRING(o) + 1, 'x', n - 1); PyList_Append(l, o); Py_DECREF(o); } return l; }
/* texts */
static PyObject *txt(int max, int n) { PyObject *o = PyUnicode_New(n, max); if (o) for (int i = 0; i < n; i++) PyUnicode_WRITE(PyUnicode_KIND(o), PyUnicode_DATA(o), i, max - i); return o; }
#define U(o) PyUnicode_WRITE(PyUnicode_KIND(o), PyUnicode_DATA(o), 2, '!')
NEW(str_ascii, txt(122, 6), U(o)) NEW(str_latin1, txt(255, 6), U(o)) NEW(str_two, txt(0x20ac, 6), U(o)) NEW(str_four, txt(0x1f600, 6), U(o))
NEW(str_copy, _PyUnicode_Copy(a), U(o)) NEW(str_size, PyUnicode_FromStringAndSize("abcde", 5), U(o))
static PyObject *str_resize(PyObject *m, PyObject *a) {
  PyObject *l = PyList_New(0); for (int n = 3; n < 40; n += 17) { PyObject *o = txt(0x20ac, 8); if (PyUnicode_Resize(&o, n)) return NULL;
    for (int i = 1; i < n; i++) PyUnicode_WRITE(PyUnicode_KIND(o), PyUnicode_DATA(o), i, 0x2000 + i); PyList_Append(l, o); Py_DECREF(o); } return l; }
/* tuples and lists */
#define T(o) { PyObject *old = PyTuple_GET_ITEM(o, 1); PyTuple_SET_ITEM(o, 1, PyUnicode_FromString("new")); Py_XDECREF(old); }
static PyObject *tup(void) { PyObject *o = PyTuple_New(3); for (int i = 0; i < 3; i++) PyTuple_SET_ITEM(o, i, PyLong_FromLong(i + 1000)); return o; }
NEW(tuple_new, tup(), T(o)) NEW(tuple_pack, PyTuple_Pack(3, a, a, a), T(o)) NEW(tuple_slice, PyTuple_GetSlice(a, 1, 4), T(o)) NEW(tuple_list, PyList_AsTuple(a), T(o)) NEW(tuple_seq, PySequence_Tuple(a), T(o))
NEW(tuple_add, PySequence_Concat(a, a), T(o)) NEW(tuple_build, Py_BuildValue("(iis)", 5000, 6000, "x"), T(o))
static PyObject *tuple_resize(PyObject *m, PyObject *a) { PyObject *o = tup(); if (_PyTuple_Resize(&o, 5)) return NULL; PyTuple_SET_ITEM(o, 3, Py_NewRef(a)); PyTuple_SET_ITEM(o, 4, Py_NewRef(a)); T(o); if (_PyTuple_Resize(&o, 4)) return NULL; return o; }
#define L(o) { PyObject *old = PyList_GET_ITEM(o, 1); PyList_SET_ITEM(o, 1, PyUnicode_FromString("new")); Py_XDECREF(old); }
static PyObject *lst(void) { PyObject *o = PyList_New(3); for (int i = 0; i < 3; i++) PyList_SET_ITEM(o, i, PyLong_FromLong(i + 1000)); return o; }
NEW(list_new, lst(), L(o)) NEW(list_seq, PySequence_List(a), L(o)) NEW(list_slice, PySequence_GetSlice(a, 1, 4), L(o))
NEW(bytearray_new, PyByteArray_FromStringAndSize("abcde", 5), PyByteArray_AS_STRING(o)[2] = '!') NEW(bytearray_null, PyByteArray_FromStringAndSize(NULL, 5), memcpy(PyByteArray_AS_STRING(o), "abcde", 5))
#define F(n) {#n, n, METH_O},
static PyMethodDef d[] = { F(int_new1) F(int_new2) F(int_new4) F(int_copy) F(int_copy_digit) F(int_copy_last) F(int_bytes) F(int_bytes12) F(int_long) F(int_llong) F(int_ull) F(int_text) F(int_double) F(int_neg) F(int_add) F(int_shift)
  F(float_new) F(float_add) F(complex_new) F(complex_add) F(later) F(bytes_null) F(bytes_size) F(bytes_string) F(bytes_utf8) F(bytes_ascii) F(bytes_latin1)
  F(bytes_resize) F(str_ascii) F(str_latin1) F(str_two) F(str_four) F(str_copy) F(str_size) F(str_resize)
  F(tuple_new) F(tuple_pack) F(tuple_slice) F(tuple_list) F(tuple_seq) F(tuple_add) F(tuple_build) F(tuple_resize) F(list_new) F(list_seq) F(list_slice) F(bytearray_new) F(bytearray_null) {0}};
static struct PyModuleDef md = {PyModuleDef_HEAD_INIT, "anew", 0, -1, d};
PyMODINIT_FUNC PyInit_anew(void) { return PyModule_Create(&md); }
