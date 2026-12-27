/* Texts with lone surrogates and with characters of a private plane, given to the functions of unicodeobject.h and made by them. */
#define PY_SSIZE_T_CLEAN
#include <Python.h>
#include <wchar.h>

/* How C sees a text: length, kind, ascii, the characters. */
static PyObject *see(PyObject *self, PyObject *o) {
  Py_ssize_t n = PyUnicode_GET_LENGTH(o);
  PyObject *l = PyList_New(0);
  for (Py_ssize_t i = 0; i < n; i++) {
    PyObject *c = PyLong_FromUnsignedLong(PyUnicode_READ_CHAR(o, i));
    if (PyUnicode_ReadChar(o, i) != PyUnicode_READ_CHAR(o, i)) return PyErr_Format(PyExc_AssertionError, "ReadChar");
    PyList_Append(l, c);
    Py_DECREF(c);
  }
  return Py_BuildValue("niiIN", PyUnicode_GetLength(o), (int)PyUnicode_KIND(o), PyUnicode_IS_ASCII(o), PyUnicode_MAX_CHAR_VALUE(o), l);
}
/* The same characters by every way of making a text. */
static PyObject *make(PyObject *self, PyObject *o) {
  Py_ssize_t n = PyUnicode_GET_LENGTH(o);
  Py_UCS4 *u = PyUnicode_AsUCS4Copy(o);
  Py_ssize_t m;
  wchar_t *w = PyUnicode_AsWideCharString(o, &m);
  PyObject *a = PyUnicode_New(n, PyUnicode_MAX_CHAR_VALUE(o));
  for (Py_ssize_t i = 0; i < n; i++) PyUnicode_WRITE(PyUnicode_KIND(a), PyUnicode_DATA(a), i, u[i]);
  PyObject *b = PyUnicode_New(n, PyUnicode_MAX_CHAR_VALUE(o));
  for (Py_ssize_t i = 0; i < n; i++) if (PyUnicode_WriteChar(b, i, u[i]) < 0) return NULL;
  PyObject *c = PyUnicode_FromKindAndData(4, u, n), *d = PyUnicode_FromWideChar(w, m), *e = PyUnicode_FromString("");
  for (Py_ssize_t i = 0; i < n; i++) PyUnicode_AppendAndDel(&e, PyUnicode_FromOrdinal(u[i]));
  PyObject *f = PyUnicode_New(n, PyUnicode_MAX_CHAR_VALUE(o));
  if (n && PyUnicode_CopyCharacters(f, 0, o, 0, n) != n) return NULL;
  PyObject *g = PyUnicode_FromObject(o), *h = PyUnicode_FromFormat("%U|%V|%S|%R|%5U|%.2U|%-4.1U|", o, o, "x", o, o, o, o, o);
  PyObject *k = PyUnicode_FromFormat("%c%c", n ? (int)u[0] : 65, 0x10F800), *l = Py_BuildValue("u#", w, m), *p = Py_BuildValue("C", n ? (int)u[n - 1] : 66);
  PyObject *q = PyUnicode_Substring(o, 1, n - 1 > 1 ? n - 1 : 1);
  PyMem_Free(u); PyMem_Free(w);
  return Py_BuildValue("NNNNNNNNNNNN", a, b, c, d, e, f, g, h, k, l, p, q);
}
/* What the codecs of C make of it, or their error. */
static PyObject *got(PyObject *x) {
  if (x) return x;
  PyObject *e = PyErr_GetRaisedException(), *r = PyObject_Repr(e);
  Py_DECREF(e);
  return r;
}
static PyObject *codecs(PyObject *self, PyObject *o) {
  PyObject *l = PyList_New(0);
#define ADD(x) do { PyObject *v = got(x); PyList_Append(l, v); Py_DECREF(v); } while (0)
  Py_ssize_t n;
  const char *s = PyUnicode_AsUTF8AndSize(o, &n);
  ADD(s ? PyBytes_FromStringAndSize(s, n) : NULL);
  if (s) ADD(PyUnicode_FromStringAndSize(s, n));
  if (s) ADD(PyUnicode_DecodeUTF8(s, n, NULL));
  if (s) ADD(PyUnicode_FromString(s));
  if (s) ADD(PyUnicode_InternFromString(s));
  if (s) ADD(PyUnicode_DecodeFSDefaultAndSize(s, n));
  if (s) ADD(Py_BuildValue("s#", s, n));
  ADD(PyUnicode_AsUTF8String(o));
  ADD(PyUnicode_AsLatin1String(o));
  ADD(PyUnicode_AsASCIIString(o));
  ADD(PyUnicode_AsUTF16String(o));
  ADD(PyUnicode_AsUTF32String(o));
  ADD(PyUnicode_AsUnicodeEscapeString(o));
  ADD(PyUnicode_AsRawUnicodeEscapeString(o));
  ADD(PyUnicode_EncodeFSDefault(o));
  ADD(PyUnicode_AsEncodedString(o, "utf-8", "surrogatepass"));
  ADD(PyUnicode_AsEncodedString(o, "ascii", "backslashreplace"));
  PyObject *b = PyUnicode_AsEncodedString(o, "utf-8", "surrogatepass");
  ADD(PyUnicode_DecodeUTF8(PyBytes_AS_STRING(b), PyBytes_GET_SIZE(b), "surrogatepass"));
  ADD(PyUnicode_DecodeUTF8(PyBytes_AS_STRING(b), PyBytes_GET_SIZE(b), "surrogateescape"));
  ADD(PyUnicode_DecodeUTF8(PyBytes_AS_STRING(b), PyBytes_GET_SIZE(b), "strict"));
  ADD(PyUnicode_FromFormat("%s", PyBytes_AS_STRING(b)));
  ADD(PyUnicode_FromEncodedObject(b, "utf-8", "replace"));
  Py_DECREF(b);
  PyObject *t = PyUnicodeDecodeError_Create("utf-8", "abc", 3, 0, 1, "why");
  Py_DECREF(t);
  t = PyObject_CallFunction(PyExc_UnicodeEncodeError, "sOnns", "enc", o, (Py_ssize_t)0, (Py_ssize_t)50, "why");
  Py_ssize_t i, j;
  PyUnicodeEncodeError_GetStart(t, &i); PyUnicodeEncodeError_GetEnd(t, &j);
  ADD(Py_BuildValue("nnN", i, j, PyUnicodeEncodeError_GetObject(t)));
  Py_DECREF(t);
  return l;
}
/* Two texts. */
static PyObject *two(PyObject *self, PyObject *args) {
  PyObject *a, *b;
  if (!PyArg_ParseTuple(args, "UU", &a, &b)) return NULL;
  PyObject *l = PyList_New(0), *d = PyDict_New();
  ADD(PyUnicode_Concat(a, b));
  ADD(PyLong_FromLong(PyUnicode_Compare(a, b)));
  for (int op = 0; op < 6; op++) ADD(PyUnicode_RichCompare(a, b, op));
  ADD(PyBool_FromLong(PyObject_Hash(a) == PyObject_Hash(b)));
  ADD(PyLong_FromLong(PyUnicode_Contains(a, b)));
  ADD(PyLong_FromSsize_t(PyUnicode_Find(a, b, 0, 100, 1)));
  ADD(PyLong_FromSsize_t(PyUnicode_Count(a, b, 0, 100)));
  ADD(PyLong_FromSsize_t(PyUnicode_Tailmatch(a, b, 0, 100, 1)));
  if (PyUnicode_GET_LENGTH(b)) ADD(PyLong_FromSsize_t(PyUnicode_FindChar(a, PyUnicode_READ_CHAR(b, 0), 0, PyUnicode_GET_LENGTH(a), 1)));
  if (PyUnicode_GET_LENGTH(b)) ADD(PyUnicode_Split(a, b, -1));
  ADD(PyUnicode_Replace(a, b, a, -1));
  ADD(PyUnicode_Join(a, args));
  ADD(PyUnicode_Partition(a, b));
  PyDict_SetItem(d, a, b);
  ADD(PyBool_FromLong(PyDict_Contains(d, b)));
  ADD(PyDict_Copy(d));
  Py_DECREF(d);
  PyObject *c = Py_NewRef(a);
  PyUnicode_InternInPlace(&c);
  ADD(c);
  PyObject *m = PyModule_NewObject(a);
  if (m) { PyObject_SetAttr(m, a, b); ADD(PyObject_GetAttr(m, a)); ADD(PyModule_GetNameObject(m)); Py_DECREF(m); } else ADD(NULL);
  return l;
}
static PyObject *one(PyObject *self, PyObject *args) {
  int c;
  if (!PyArg_ParseTuple(args, "C", &c)) return NULL;
  Py_UCS4 u = c;
  return Py_BuildValue("iIIIiiiiiiiidN", c, Py_UNICODE_TOLOWER(u), Py_UNICODE_TOUPPER(u), Py_UNICODE_TOTITLE(u), !!Py_UNICODE_ISLOWER(u), !!Py_UNICODE_ISUPPER(u),
    !!Py_UNICODE_ISALPHA(u), !!Py_UNICODE_ISALNUM(u), !!Py_UNICODE_ISSPACE(u), !!Py_UNICODE_ISPRINTABLE(u), Py_UNICODE_TODIGIT(u), Py_UNICODE_TODECIMAL(u),
    Py_UNICODE_TONUMERIC(u), PyUnicode_FromOrdinal(c));
}
static PyMethodDef methods[] = {{"see", see, METH_O}, {"make", make, METH_O}, {"codecs", codecs, METH_O}, {"two", two, METH_VARARGS}, {"one", one, METH_VARARGS}, {NULL}};
static struct PyModuleDef def = {PyModuleDef_HEAD_INIT, "points", NULL, -1, methods};
PyMODINIT_FUNC PyInit_points(void) { return PyModule_Create(&def); }
